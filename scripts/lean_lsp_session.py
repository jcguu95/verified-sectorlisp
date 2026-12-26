#!/usr/bin/env python3
"""Run a bounded Lean LSP interaction with a pinned Linux runtime."""
import hashlib
import json
import os
from pathlib import Path
import queue
import subprocess
import threading
import time
import sys

root = Path(__file__).resolve().parents[1]
if sys.platform != 'linux':
    raise SystemExit('This interaction requires the pinned Linux runtime')
runtime_path = os.environ.get('SECTORLISP_LEAN_RUNTIME')
if not runtime_path:
    raise SystemExit('Set SECTORLISP_LEAN_RUNTIME to an existing pinned Lean 4.35.0-rc3 runtime')
sysroot = Path(runtime_path)
if not sysroot.is_absolute():
    raise SystemExit('SECTORLISP_LEAN_RUNTIME must be an absolute path')
lean = sysroot / 'bin/lean'
assert hashlib.sha256(lean.read_bytes()).hexdigest() == 'bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38'
subprocess.run(['sha256sum', '-c', 'verification/source-and-imports.sha256'], cwd=root, check=True)
env = dict(os.environ)
for name in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'LD_LIBRARY_PATH'):
    env.pop(name, None)
env['LEAN_SYSROOT'] = str(sysroot)
# Use the server's no-Lake fallback with the already verified import path.
# Direct Lean artifacts have no Lake build traces; --no-build would reject them.
no_lake = root / 'build/lsp-no-lake'
assert not no_lake.exists()
env['LAKE'] = str(no_lake)
env['LEAN_PATH'] = ':'.join([str(root / '.lake/build/lib/lean'), str(root), str(sysroot / 'lib/lean')])
messages = queue.Queue()
transcript = []
started = time.monotonic()
run_name = sys.argv[4] if len(sys.argv) > 4 else 'session'
assert run_name and all(c.isalnum() or c in '_-' for c in run_name)
server_err = root / ('evidence/interactive-%s-server-stderr.log' % run_name)
with server_err.open('wb') as err:
    proc = subprocess.Popen([str(lean), '--server'], cwd=root, env=env,
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err)
    def reader():
        try:
            while True:
                length = None
                while True:
                    line = proc.stdout.readline()
                    if not line:
                        raise EOFError('Lean server stdout closed')
                    if line in (b'\r\n', b'\n'):
                        break
                    if line.lower().startswith(b'content-length:'):
                        length = int(line.split(b':', 1)[1])
                if length is None:
                    raise ValueError('missing Content-Length')
                data = proc.stdout.read(length)
                if len(data) != length:
                    raise EOFError('short JSON-RPC body')
                messages.put(json.loads(data))
        except Exception as exc:
            messages.put({'readerError': str(exc)})
    threading.Thread(target=reader, daemon=True).start()
    def send(message):
        transcript.append({'direction': 'client', 'message': message})
        body = json.dumps(message).encode()
        proc.stdin.write(('Content-Length: %d\r\n\r\n' % len(body)).encode() + body)
        proc.stdin.flush()
    def notification(method, params):
        send({'jsonrpc': '2.0', 'method': method, 'params': params})
    serial = 0
    def request(method, params):
        global serial
        serial += 1
        ident = serial
        send({'jsonrpc': '2.0', 'id': ident, 'method': method, 'params': params})
        deadline = time.monotonic() + 45
        while True:
            if time.monotonic() >= deadline:
                raise TimeoutError(method)
            message = messages.get(timeout=max(0.1, deadline - time.monotonic()))
            transcript.append({'direction': 'server', 'message': message})
            if 'readerError' in message:
                raise RuntimeError(message)
            if 'method' in message and 'id' in message:
                # Acknowledge server capability registration without a GUI client.
                send({'jsonrpc': '2.0', 'id': message['id'], 'result': None})
            if message.get('id') == ident and 'method' not in message:
                if 'error' in message:
                    raise RuntimeError(message['error'])
                return message.get('result')
    try:
        request('initialize', {'processId': os.getpid(), 'rootUri': root.as_uri(),
            'capabilities': {}, 'initializationOptions': {'hasWidgets': False}})
        notification('initialized', {})
        document = (root / sys.argv[1]).resolve()
        assert document.is_file() and root in document.parents
        uri = document.as_uri()
        text = document.read_text()
        version = 1
        notification('textDocument/didOpen', {'textDocument': {'uri': uri,
            'languageId': 'lean4', 'version': version, 'text': text}, 'dependencyBuildMode': 'never'})
        request('textDocument/waitForDiagnostics', {'uri': uri, 'version': version})
        commands = root / 'build/lsp-commands' / run_name
        commands.mkdir(parents=True, exist_ok=True)
        assert not list(commands.glob('*.json')), 'Use a fresh run name; old commands are never replayed'
        def snapshot(step, position):
            goal = request('$/lean/plainGoal', {'textDocument': {'uri': uri}, 'position': position})
            rows = [item['message']['params'] for item in transcript
                if item['direction'] == 'server'
                and item['message'].get('method') == 'textDocument/publishDiagnostics'
                and item['message']['params'].get('uri') == uri
                and item['message']['params'].get('version') == version]
            diagnostics = rows[-1].get('diagnostics', []) if rows else []
            row = {'step': step, 'version': version, 'goal': goal,
                'diagnostics': diagnostics,
                'source_sha256': hashlib.sha256(text.encode()).hexdigest(),
                'command_directory': str(commands)}
            target = root / ('evidence/interactive-%s-step-%d.json' % (run_name, step))
            temp = target.with_suffix('.tmp')
            temp.write_text(json.dumps(row, indent=2) + '\n')
            temp.replace(target)
            print(json.dumps(row), flush=True)
            return row
        snapshot(0, {'line': int(sys.argv[2]), 'character': int(sys.argv[3])})
        step = 1
        deadline = time.monotonic() + 600
        while True:
            path = commands / ('%d.json' % step)
            while not path.exists():
                if time.monotonic() > deadline:
                    raise TimeoutError('waiting for interactive command')
                time.sleep(0.25)
            command = json.loads(path.read_text())
            assert command['step'] == step
            if command.get('finish'):
                notification('textDocument/didClose', {'textDocument': {'uri': uri}})
                request('shutdown', None)
                notification('exit', None)
                proc.wait(timeout=10)
                assert proc.returncode == 0
                break
            if 'text' in command:
                text = command['text']
                version += 1
                notification('textDocument/didChange', {'textDocument': {'uri': uri, 'version': version},
                    'contentChanges': [{'text': text}]})
                request('textDocument/waitForDiagnostics', {'uri': uri, 'version': version})
            snapshot(step, command['position'])
            step += 1
        print(json.dumps({'interactive_session_complete': True, 'server_exit_code': proc.returncode,
                          'steps': step, 'seconds': time.monotonic() - started}), flush=True)
    finally:
        (root / ('evidence/interactive-%s-transcript.json' % run_name)).write_text(json.dumps(transcript, indent=2) + '\n')
        if proc.poll() is None:
            proc.terminate()
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait(timeout=5)
