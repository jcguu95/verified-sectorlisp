#!/usr/bin/env python3
"""Audit clean dependency-context records without executing Lean."""
import hashlib
from functools import cache
import json
import re
import subprocess
from pathlib import Path
from git_blob_reader import GitBlobReader

root = Path(__file__).resolve().parents[1]
blob_reader = GitBlobReader(root)
def sha(data): return hashlib.sha256(data).hexdigest()
@cache
def gitfile(head, path):
    return blob_reader.read(head, path)
def load(path): return json.loads(path.read_text())
records = {a['job_id']: a for a in map(load, (root / 'evidence').glob('machine-rep-closure-*-archive.json'))}
def current_record(a):
    if sha((root / a['source_path']).read_bytes()) != a['source_sha256']:
        return False
    artifact_path = '.lake/build/lib/lean/' + a['source_path'].removesuffix('.lean') + '.olean'
    if sha((root / artifact_path).read_bytes()) != a['artifact_sha256']:
        return False
    return all(sha((root / i['source_path']).read_bytes()) == i['source_sha256'] and
               sha((root / ('.lake/build/lib/lean/' + i['source_path'].removesuffix('.lean') + '.olean')).read_bytes()) == i['artifact_sha256']
               for i in a['imports'])
current_records = {job:a for job,a in records.items() if current_record(a)}
by_source = {a['source_path']: a for a in current_records.values()}
assert len(by_source) == len({a['source_path'] for a in records.values()}), 'a checked source has no current dependency-context archive'
superseded = sorted(set(records) - set(current_records))
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
current_closure = True
for job, a in records.items():
    r = load(root / ('evidence/' + job + '-receipt.json'))
    assert r['state'] == 'succeeded' and r['exit_code'] == 0
    assert r['worktree_status_sha256'] == sha(b'')
    assert a['repo_head'] == r['repo_head']
    source = gitfile(r['repo_head'], r['source_path'])
    assert sha(source) == r['source_sha256'] == a['source_sha256']
    if job in current_records:
        current_closure = current_closure and (root / r['source_path']).read_bytes() == source
    assert not re.search(r'\b(sorry|admit|axiom)\b', source.decode())
    checkpoint = root / a['checkpoint']
    manifest = (checkpoint / 'compute-inputs.json').read_bytes()
    assert manifest == blob_reader.read_verification_input(r['repo_head'], 'compute-inputs.json')
    assert sha(manifest) == r['input_manifest_sha256'] == a['input_manifest_sha256']
    pins = json.loads(manifest)['sources_and_imported_artifacts']
    assert pins[r['source_path']] == r['source_sha256']
    bundle = checkpoint / 'source.bundle'
    assert sha(bundle.read_bytes()) == a['source_bundle_sha256']
    assert subprocess.check_output(['git', 'bundle', 'list-heads', str(bundle)], cwd=root, text=True).strip() == r['repo_head'] + ' HEAD'
    artifact = checkpoint / (job + '-' + Path(r['artifact_path']).name)
    assert sha(artifact.read_bytes()) == r['artifact_sha256'] == a['artifact_sha256']
    if job in current_records:
        current_closure = current_closure and sha((root / r['artifact_path']).read_bytes()) == r['artifact_sha256']
    log = (root / ('evidence/' + job + '-log.log')).read_bytes()
    assert sha(log) == r['output_sha256'] and b'error:' not in log and b'sorryAx' not in log
    declarations = {}
    for name, detail in re.findall(r"'([^']+)' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)", log.decode()):
        match = re.search(r'\[([^\]]*)\]', detail)
        dependencies = match[1].split(', ') if match and match[1] else []
        declarations[name] = dependencies
    assert declarations == a['axiom_declarations']
    requested = set(re.findall(r'^#print axioms ([\w.]+)', source.decode(), re.M))
    assert requested <= a['axiom_declarations'].keys()
    assert all(set(v) <= allowed for v in a['axiom_declarations'].values())
    assert a['all_imports_fresh_clean']
    seen = set()
    def visit(path):
        if path in seen: return
        seen.add(path)
        for name in re.findall(r'^import (SectorLisp[^\s]+)', gitfile(r['repo_head'], path).decode(), re.M):
            visit(name.replace('.', '/') + '.lean')
    visit(r['source_path'])
    assert seen - {r['source_path']} == {i['source_path'] for i in a['imports']}
    for i in a['imports']:
        assert i['job_id'] in records, (job, 'missing fresh dependency', i['job_id'])
        dep = records[i['job_id']]
        assert dep['source_path'] == i['source_path']
        assert sha(gitfile(r['repo_head'], i['source_path'])) == i['source_sha256'] == dep['source_sha256']
        artifact_path = '.lake/build/lib/lean/' + i['source_path'].removesuffix('.lean') + '.olean'
        assert pins[artifact_path] == i['artifact_sha256'] == dep['artifact_sha256']
        assert i['receipt_worktree_status_sha256'] == sha(b'')
        assert i['receipt_repo_head'] == dep['repo_head']
roots = {'SectorLisp/X86.lean', 'SectorLisp/X86/ConsAudit.lean',
         'SectorLisp/X86/HeapRepAudit.lean', 'SectorLisp/X86/GcAudit.lean',
         'SectorLisp/X86/GcRecursionFrames.lean', 'SectorLisp/X86/GcLispBoundary.lean'}
assert roots <= by_source.keys(), ('missing completed roots', roots - by_source.keys())
report = {'fresh_clean_job_count': len(by_source),
          'historical_clean_archive_count': len(records),
          'superseded_historical_archives_preserved': superseded,
          'current_archive_selection_requires_exact_main_import_sources_and_artifacts': True,
          'roots': sorted(roots),
          'historical_receipt_import_closure_verified': True,
          'current_import_closure_verified': current_closure,
          'active_artifact_use_requires_rechecking_changed_dependency_closure': True,
          'exact_committed_source_and_input_manifest_verified': True,
          'transitive_artifact_dependency_context_verified': True,
          'all_imports_have_new_clean_receipts': True,
          'historical_dirty_receipts_preserved_and_unused_in_current_closure': True,
          'recursive_gc_machine_refinement_verified': False,
          'evaluator_machine_refinement_verified': False,
          'binary_verified': False, 'local_lean_execution': False}
(root / 'evidence/machine-rep-closure-verification.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
