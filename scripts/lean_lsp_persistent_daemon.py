#!/usr/bin/env python3
"""Persistent file-spool Lean LSP daemon using the pinned Linux runtime.

commands/1.json, commands/2.json, ... are consumed exactly once. Operations:
open/change/snapshot/goal/diagnostics/close/ping/request/finish. Open/change use
{"path":"Current.lean","text":"...","position":{"line":0,"character":0}}.
Results and status are atomic JSON files; command errors preserve the server.
No Lake builds, runtime installation, command replay, or automatic restarts.
"""
import argparse
from datetime import datetime, timezone, timedelta
import fcntl
import hashlib
import json
import os
from pathlib import Path
import queue
import subprocess
import sys
import threading
import time

RUNTIME_SHA = "bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38"


def stamp():
    return datetime.now(timezone(timedelta(hours=-6))).isoformat(timespec="seconds")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def atomic_json(path, value):
    temporary = path.with_name(path.name + ".tmp-" + str(os.getpid()))
    temporary.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")
    temporary.replace(path)


class Client:
    def __init__(self, proc, transcript, timeout):
        self.proc = proc
        self.transcript = transcript
        self.timeout = timeout
        self.messages = queue.Queue()
        self.diagnostics = {}
        self.replies = {}
        self.serial = 0
        threading.Thread(target=self.reader, daemon=True).start()

    def record(self, direction, message):
        self.transcript.write(json.dumps({"time_utc_minus_6": stamp(),
            "direction": direction, "message": message}, ensure_ascii=False) + "\n")
        self.transcript.flush()

    def reader(self):
        try:
            while True:
                length = None
                while True:
                    line = self.proc.stdout.readline()
                    if not line:
                        raise EOFError("Lean server stdout closed")
                    if line in (b"\r\n", b"\n"):
                        break
                    if line.lower().startswith(b"content-length:"):
                        length = int(line.split(b":", 1)[1])
                if length is None:
                    raise ValueError("Missing LSP Content-Length")
                body = self.proc.stdout.read(length)
                if len(body) != length:
                    raise EOFError("Incomplete LSP response body")
                self.messages.put(json.loads(body))
        except Exception as error:
            self.messages.put({"reader_error": str(error)})

    def send(self, message):
        self.record("client", message)
        body = json.dumps(message, ensure_ascii=False).encode()
        self.proc.stdin.write(("Content-Length: %d\r\n\r\n" % len(body)).encode() + body)
        self.proc.stdin.flush()

    def notify(self, method, params):
        self.send({"jsonrpc": "2.0", "method": method, "params": params})

    def consume(self, message):
        self.record("server", message)
        if "reader_error" in message:
            raise RuntimeError(message["reader_error"])
        method = message.get("method")
        if method == "textDocument/publishDiagnostics":
            params = message["params"]
            self.diagnostics[params["uri"]] = params
        if method is not None and "id" in message:
            result = None
            if method == "workspace/configuration":
                result = [{} for _ in message.get("params", {}).get("items", [])]
            self.send({"jsonrpc": "2.0", "id": message["id"], "result": result})
        elif "id" in message:
            self.replies[message["id"]] = message

    def drain(self):
        while True:
            try:
                self.consume(self.messages.get_nowait())
            except queue.Empty:
                return

    def request(self, method, params, timeout=None):
        self.serial += 1
        ident = self.serial
        self.send({"jsonrpc": "2.0", "id": ident, "method": method, "params": params})
        deadline = time.monotonic() + (self.timeout if timeout is None else timeout)
        while ident not in self.replies:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise TimeoutError(method + ": request timed out; server was not restarted")
            try:
                self.consume(self.messages.get(timeout=min(remaining, 1.0)))
            except queue.Empty:
                if self.proc.poll() is not None:
                    raise RuntimeError("Lean server exited: " + str(self.proc.returncode))
        reply = self.replies.pop(ident)
        if "error" in reply:
            raise RuntimeError(json.dumps(reply["error"], ensure_ascii=False))
        return reply.get("result")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", required=True)
    parser.add_argument("--workspace", required=True)
    parser.add_argument("--agent", required=True)
    parser.add_argument("--idle-hours", type=float, default=12.0)
    parser.add_argument("--request-timeout", type=float, default=120.0)
    args = parser.parse_args()
    if sys.platform != "linux":
        raise RuntimeError("This daemon requires the pinned Linux runtime")
    if args.idle_hours < 12 or args.request_timeout <= 0:
        raise ValueError("Use at least 12 idle hours and a positive request timeout")
    project = Path(args.project).resolve()
    workspace = Path(args.workspace).resolve()
    runtime_path = os.environ.get("SECTORLISP_LEAN_RUNTIME")
    if not runtime_path:
        raise RuntimeError("Set SECTORLISP_LEAN_RUNTIME to an existing pinned Lean 4.35.0-rc3 runtime")
    sysroot = Path(runtime_path)
    if not sysroot.is_absolute():
        raise RuntimeError("SECTORLISP_LEAN_RUNTIME must be an absolute path")
    sysroot = sysroot.resolve()
    lean = sysroot / "bin/lean"
    if digest(lean.read_bytes()) != RUNTIME_SHA:
        raise RuntimeError("Verified Lean runtime SHA mismatch")
    if not (project / ".lake/build/lib/lean").is_dir():
        raise RuntimeError("Verified project artifact directory is missing")
    workspace.mkdir(parents=True, exist_ok=True)
    commands = workspace / "commands"
    results = workspace / "results"
    commands.mkdir(exist_ok=True)
    results.mkdir(exist_ok=True)
    lock = (workspace / "daemon.lock").open("a+")
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    if list(commands.glob("*.json")) or list(results.glob("*.json")):
        raise RuntimeError("Use a fresh workspace; old commands/results are never replayed")
    env = dict(os.environ)
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LD_LIBRARY_PATH"):
        env.pop(name, None)
    fake_lake = workspace / "no-lake-executable"
    if fake_lake.exists():
        raise RuntimeError("No-Lake fallback path unexpectedly exists")
    env["LAKE"] = str(fake_lake)
    env["LEAN_SYSROOT"] = str(sysroot)
    env["LEAN_PATH"] = ":".join([str(project / ".lake/build/lib/lean"), str(project), str(sysroot / "lib/lean")])
    head = subprocess.run(["git", "-C", str(project), "rev-parse", "HEAD"],
        check=True, capture_output=True, text=True).stdout.strip()
    pinfile = project / "verification" / "source-and-imports.sha256"
    pin_sha = digest(pinfile.read_bytes()) if pinfile.exists() else None
    started = stamp()
    documents = {}
    state = {"agent": args.agent, "runner_pid": os.getpid(), "server_pid": None,
        "project": str(project), "workspace": str(workspace), "project_head_at_start": head,
        "runtime_sha256": RUNTIME_SHA, "source_import_manifest_sha256_at_start": pin_sha,
        "started_utc_minus_6": started, "state": "STARTING", "step": 0,
        "formal_artifact_qualification": False}
    status = workspace / "status.json"
    atomic_json(status, state)
    proc = None
    client = None
    finished = False

    def document(command):
        path = (workspace / command.get("path", "Current.lean")).resolve()
        if workspace not in path.parents:
            raise ValueError("Document must be inside this writer's workspace")
        return path, path.as_uri()

    def snapshot(uri, command, wait=True):
        doc = documents[uri]
        if wait:
            client.request("textDocument/waitForDiagnostics", {"uri": uri, "version": doc["version"]})
        goal = None
        if "position" in command:
            goal = client.request("$/lean/plainGoal", {"textDocument": {"uri": uri}, "position": command["position"]})
        client.drain()
        diagnostics = client.diagnostics.get(uri)
        matching = diagnostics is not None and diagnostics.get("version") == doc["version"]
        rows = diagnostics.get("diagnostics", []) if matching else None
        return {"uri": uri, "version": doc["version"], "source_sha256": digest(doc["text"].encode()),
            "goal": goal, "diagnostics": rows, "diagnostics_current_version": matching,
            "diagnostics_published_version": None if diagnostics is None else diagnostics.get("version"),
            "error_count": None if rows is None else sum(d.get("severity") == 1 for d in rows)}

    try:
        with (workspace / "server-stderr.log").open("wb") as stderr, (workspace / "transcript.jsonl").open("a") as transcript:
            proc = subprocess.Popen([str(lean), "--server"], cwd=workspace, env=env,
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=stderr, start_new_session=True)
            state["server_pid"] = proc.pid
            client = Client(proc, transcript, args.request_timeout)
            initialized = client.request("initialize", {"processId": os.getpid(), "rootUri": workspace.as_uri(),
                "capabilities": {}, "initializationOptions": {"hasWidgets": False}})
            client.notify("initialized", {})
            state.update(state="READY", updated_utc_minus_6=stamp(), initialization_complete=True)
            atomic_json(workspace / "ready.json", {**state, "initialize_result": initialized})
            atomic_json(status, state)
            print(json.dumps(state, ensure_ascii=False), flush=True)
            step = 1
            idle_deadline = time.monotonic() + args.idle_hours * 3600
            while True:
                client.drain()
                if proc.poll() is not None:
                    raise RuntimeError("Lean server exited unexpectedly")
                paths = [commands / (str(step) + ".json"), commands / ("%06d.json" % step)]
                available = [path for path in paths if path.exists()]
                if len(available) > 1:
                    raise RuntimeError("Duplicate command filenames for step " + str(step))
                if not available:
                    if time.monotonic() >= idle_deadline:
                        state["state"] = "IDLE_EXPIRED_AFTER_12H_OR_MORE"
                        break
                    time.sleep(0.25)
                    continue
                command = json.loads(available[0].read_text())
                if command.get("step") != step:
                    raise ValueError("Command step mismatch")
                idle_deadline = time.monotonic() + args.idle_hours * 3600
                state.update(state="BUSY", step=step, updated_utc_minus_6=stamp())
                atomic_json(status, state)
                result = {"step": step, "agent": args.agent, "server_pid": proc.pid,
                    "runner_pid": os.getpid(), "started_utc_minus_6": stamp(), "operation": command.get("op")}
                try:
                    op = command.get("op", "snapshot")
                    if op in ("open", "change", "snapshot", "goal", "diagnostics", "close"):
                        path, uri = document(command)
                        if op == "open":
                            if uri in documents:
                                raise ValueError("Document already open; use change")
                            text = command["text"] if "text" in command else path.read_text()
                            documents[uri] = {"text": text, "version": 1}
                            client.notify("textDocument/didOpen", {"textDocument": {"uri": uri,
                                "languageId": "lean4", "version": 1, "text": text}, "dependencyBuildMode": "never"})
                        elif op == "change":
                            doc = documents[uri]
                            doc.update(text=command["text"], version=doc["version"] + 1)
                            client.notify("textDocument/didChange", {"textDocument": {"uri": uri,
                                "version": doc["version"]}, "contentChanges": [{"text": doc["text"]}]})
                        elif op == "close":
                            client.notify("textDocument/didClose", {"textDocument": {"uri": uri}})
                            documents.pop(uri)
                        if op != "close":
                            result.update(snapshot(uri, command, command.get("wait", True)))
                    elif op == "request":
                        result["result"] = client.request(command["method"], command.get("params"))
                    elif op == "ping":
                        result["open_documents"] = {uri: {"version": doc["version"],
                            "source_sha256": digest(doc["text"].encode())} for uri, doc in documents.items()}
                    elif op == "finish":
                        finished = True
                    else:
                        raise ValueError("Unknown operation " + str(op))
                    result["ok"] = True
                except Exception as error:
                    result.update(ok=False, error={"kind": type(error).__name__, "message": str(error)},
                        server_alive=proc.poll() is None, automatic_restart=False, command_replayed=False)
                result["finished_utc_minus_6"] = stamp()
                atomic_json(results / (str(step) + ".json"), result)
                print(json.dumps(result, ensure_ascii=False), flush=True)
                state.update(state="READY" if proc.poll() is None else "SERVER_EXITED", step=step,
                    updated_utc_minus_6=stamp(), last_result_ok=result["ok"])
                atomic_json(status, state)
                step += 1
                if finished:
                    break
            for uri in list(documents):
                client.notify("textDocument/didClose", {"textDocument": {"uri": uri}})
            client.request("shutdown", None, timeout=10)
            client.notify("exit", None)
            proc.wait(timeout=10)
            state.update(state="FINISHED" if finished else state["state"], server_exit_code=proc.returncode,
                updated_utc_minus_6=stamp())
            atomic_json(status, state)
    except Exception as error:
        state.update(state="FAILED", error={"kind": type(error).__name__, "message": str(error)},
            updated_utc_minus_6=stamp(), automatic_restart=False, command_replayed=False)
        atomic_json(status, state)
        raise
    finally:
        if proc is not None and proc.poll() is None:
            proc.terminate()
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait(timeout=5)
        lock.close()


if __name__ == "__main__":
    main()
