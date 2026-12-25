#!/usr/bin/env python3
"""Retain one clean remote host result and its exact input/dependency provenance."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from git_blob_reader import GitBlobReader

root = Path(__file__).resolve().parents[1]
blob_reader = GitBlobReader(root)
job = sys.argv[1]
def digest(data): return hashlib.sha256(data).hexdigest()
def gitfile(head, path):
    return blob_reader.read(head, path)
def read(path): return json.loads(path.read_text())
def resolve_axiom_requests(source_text, source_module, declarations):
    """Bind each source audit to its exact public or unique local private name."""
    requested = re.findall(r'^#print axioms ([\w.]+)', source_text, re.M)
    resolved = {}
    for name in requested:
        if name in declarations:
            resolved[name] = name
            continue
        local = name.rsplit('.', 1)[-1]
        assert re.search(r'^private (?:theorem|def|abbrev|opaque) ' + re.escape(local) + r'(?:\s|[({:])', source_text, re.M), ('missing private declaration', name)
        pattern = r'_private\.' + re.escape(source_module) + r'\.[0-9]+\.' + re.escape(name)
        candidates = [printed for printed in declarations if re.fullmatch(pattern, printed)]
        assert len(candidates) == 1, ('missing or ambiguous local private audit', name, candidates)
        resolved[name] = candidates[0]
    return resolved

def source_without_comments(text):
    """Blank nested Lean comments; retain literals and fail on unclosed blocks."""
    result = []
    index = 0
    depth = 0
    in_string = False
    while index < len(text):
        if depth:
            if text.startswith('/-', index):
                depth += 1
                result.extend('  ')
                index += 2
            elif text.startswith('-/', index):
                depth -= 1
                result.extend('  ')
                index += 2
            else:
                result.append('\n' if text[index] == '\n' else ' ')
                index += 1
        elif in_string:
            result.append(text[index])
            if text[index] == '\\' and index + 1 < len(text):
                index += 1
                result.append(text[index])
            elif text[index] == '"':
                in_string = False
            index += 1
        elif text[index] == '«':
            end = text.find('»', index + 1)
            assert end != -1, 'unclosed quoted Lean identifier'
            result.extend(text[index:end + 1])
            index = end + 1
        elif re.match(r'r#*"', text[index:]):
            raise AssertionError('raw Lean string requires explicit source gate support')
        elif text[index] == "'" and (literal := re.match(r"'(?:\\.|\\[A-Za-z0-9{}]+|[^\\'\n])'", text[index:])):
            result.extend(literal[0])
            index += len(literal[0])
        elif text.startswith('/-', index):
            depth = 1
            result.extend('  ')
            index += 2
        elif text.startswith('--', index):
            while index < len(text) and text[index] != '\n':
                result.append(' ')
                index += 1
        else:
            result.append(text[index])
            in_string = text[index] == '"'
            index += 1
    assert depth == 0, 'unclosed Lean block comment'
    return ''.join(result)

receipt = read(root / ('evidence/' + job + '-receipt.json'))
assert receipt['state'] == 'succeeded' and receipt['exit_code'] == 0
assert receipt['worktree_status_sha256'] == digest(b'')
head = receipt['repo_head']
manifest_bytes = blob_reader.read_verification_input(head, 'compute-inputs.json')
assert digest(manifest_bytes) == receipt['input_manifest_sha256']
pins = json.loads(manifest_bytes)['sources_and_imported_artifacts']
source = gitfile(head, receipt['source_path'])
assert digest(source) == receipt['source_sha256'] == pins[receipt['source_path']]
log_path = root / ('evidence/' + job + '-log.log')
log = log_path.read_text()
assert digest(log_path.read_bytes()) == receipt['output_sha256']
assert 'error:' not in log and 'sorryAx' not in log
assert not re.search(r'\b(sorry|admit|axiom)\b', source_without_comments(source.decode()))
declarations = {}
for name, detail in re.findall(r"'([^']+)' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)", log):
    match = re.search(r'\[([^\]]*)\]', detail)
    axioms = [item.strip() for item in match[1].split(',')] if match and match[1] else []
    assert set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
    declarations[name] = axioms
requested_declarations = resolve_axiom_requests(source.decode(), receipt['source_path'].removesuffix('.lean').replace('/', '.'), declarations)
seen = set()
def visit(path):
    if path in seen: return
    seen.add(path)
    for name in re.findall(r'^import (SectorLisp[^\s]+)', gitfile(head, path).decode(), re.M):
        visit(name.replace('.', '/') + '.lean')
visit(receipt['source_path'])
all_receipts = [read(p) for p in (root / 'evidence').glob('*-receipt.json')]
imports = []
for path in sorted(seen - {receipt['source_path']}):
    artifact = '.lake/build/lib/lean/' + path.removesuffix('.lean') + '.olean'
    source_sha = digest(gitfile(head, path))
    assert pins[path] == source_sha and artifact in pins
    candidates = [r for r in all_receipts if r.get('state') == 'succeeded'
                  and r.get('exit_code') == 0 and r.get('source_path') == path
                  and r.get('source_sha256') == source_sha
                  and r.get('artifact_sha256') == pins[artifact]]
    assert candidates, path
    selected = max(candidates, key=lambda r: (r['finished_at_utc'], r['job_id']))
    imports.append({'source_path': path, 'source_sha256': source_sha,
                    'artifact_sha256': pins[artifact], 'job_id': selected['job_id'],
                    'receipt_repo_head': selected['repo_head'],
                    'receipt_worktree_status_sha256': selected['worktree_status_sha256']})
checkpoint = root / '.lake/checkpoints/rep-closure' / job
checkpoint.mkdir(parents=True, exist_ok=True)
def retain(path, data):
    if path.exists(): assert path.read_bytes() == data, path
    else: path.write_bytes(data)
artifact_bytes = (root / receipt['artifact_path']).read_bytes()
assert digest(artifact_bytes) == receipt['artifact_sha256']
retain(checkpoint / (job + '-' + Path(receipt['artifact_path']).name), artifact_bytes)
bundle = Path('/tmp/slispprover-recursive.bundle').read_bytes()
assert subprocess.check_output(['git', 'bundle', 'list-heads', '/tmp/slispprover-recursive.bundle'], cwd=root, text=True).strip() == head + ' HEAD'
retain(checkpoint / 'source.bundle', bundle)
retain(checkpoint / 'compute-inputs.json', manifest_bytes)
retain(checkpoint / 'source-and-imports.sha256', blob_reader.read_verification_input(head, 'source-and-imports.sha256'))
record = {'job_id': job, 'repo_head': head, 'source_path': receipt['source_path'],
          'source_sha256': receipt['source_sha256'], 'artifact_sha256': receipt['artifact_sha256'],
          'input_manifest_sha256': receipt['input_manifest_sha256'],
          'source_bundle_sha256': digest(bundle), 'checkpoint': str(checkpoint.relative_to(root)),
          'imports': imports, 'axiom_declarations': declarations,
          'requested_axiom_declarations': requested_declarations,
          'clean_committed_main_source': True,
          'all_imports_fresh_clean': all(
               r['receipt_worktree_status_sha256'] == digest(b'') for r in imports),
          'recursive_gc_machine_refinement_verified': False,
          'evaluator_machine_refinement_verified': False, 'binary_verified': False}
record_path = root / ('evidence/' + job + '-archive.json')
retain(record_path, (json.dumps(record, indent=2) + '\n').encode())
print(json.dumps({'job_id': job, 'declarations': len(declarations),
                  'imports': len(imports), 'all_imports_fresh_clean': record['all_imports_fresh_clean']}))
