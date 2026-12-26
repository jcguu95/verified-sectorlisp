#!/usr/bin/env python3
"""Run a bounded Lean LSP interaction with a pinned Linux runtime."""
import hashlib
import json
import os
import sys
from pathlib import Path
import queue
import subprocess
import threading
import time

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
server_err = root / 'evidence/lsp-server-stderr.log'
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
        initialized = request('initialize', {'processId': os.getpid(), 'rootUri': root.as_uri(),
            'capabilities': {}, 'initializationOptions': {'hasWidgets': False}})
        notification('initialized', {})
        document = root / 'SectorLisp/LspDemo.lean'
        uri = document.as_uri()
        complete = document.read_text()
        partial = complete.replace('  exact represents_mono hk hv', '  skip')
        notification('textDocument/didOpen', {'textDocument': {'uri': uri,
            'languageId': 'lean4', 'version': 1, 'text': partial}, 'dependencyBuildMode': 'never'})
        request('textDocument/waitForDiagnostics', {'uri': uri, 'version': 1})
        line = partial.splitlines().index('  skip')
        before = request('$/lean/plainGoal', {'textDocument': {'uri': uri},
            'position': {'line': line, 'character': 6}})
        assert before and any('Represents k p v' in g for g in before['goals']), before
        initial_diags = [item['message']['params'] for item in transcript
            if item['direction'] == 'server' and item['message'].get('method') == 'textDocument/publishDiagnostics']
        assert any(d.get('severity') == 1 and 'unsolved goals' in d.get('message', '')
                   for row in initial_diags for d in row.get('diagnostics', [])), initial_diags
        change_index = len(transcript)
        notification('textDocument/didChange', {'textDocument': {'uri': uri, 'version': 2},
            'contentChanges': [{'text': complete}]})
        request('textDocument/waitForDiagnostics', {'uri': uri, 'version': 2})
        after = request('$/lean/plainGoal', {'textDocument': {'uri': uri},
            'position': {'line': line, 'character': len(complete.splitlines()[line])}})
        assert after is not None and after['goals'] == [], after
        final_diags = [item['message']['params'] for item in transcript[change_index:]
            if item['direction'] == 'server' and item['message'].get('method') == 'textDocument/publishDiagnostics']
        assert final_diags, 'No final diagnostics were published'
        assert not any(d.get('severity') == 1 for d in final_diags[-1].get('diagnostics', [])), final_diags
        notification('textDocument/didClose', {'textDocument': {'uri': uri}})
        request('shutdown', None)
        notification('exit', None)
        proc.wait(timeout=10)
        assert proc.returncode == 0, proc.returncode
        summary = {'server': str(lean), 'goal_before': before, 'goal_after': after,
                   'initial_error_observed': True, 'final_errors': 0,
                   'elapsed_seconds': time.monotonic() - started,
                   'server_exit_code': proc.returncode,
                   'document_sha256': hashlib.sha256(complete.encode()).hexdigest(),
                   'persistent_source_modified': False, 'lake_setup_disabled': True}
        (root / 'evidence/lsp-summary.json').write_text(json.dumps(summary, indent=2) + '\n')
        print(json.dumps(summary, indent=2), flush=True)
    finally:
        (root / 'evidence/lsp-transcript.json').write_text(json.dumps(transcript, indent=2) + '\n')
        if proc.poll() is None:
            proc.terminate()
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait(timeout=5)
