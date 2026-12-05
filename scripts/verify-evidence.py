#!/usr/bin/env python3
"""Verify local sources and downloaded artifacts against successful remote host receipts."""
import hashlib
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

upstream = json.loads((root / 'upstream-manifest.json').read_text())
for name, expected in upstream['files'].items():
    assert sha(root / 'upstream' / name) == expected, name

allowed = {'propext', 'Classical.choice', 'Quot.sound'}
records = []
for name in ['gc-model-v1', 'executable-copy-v1', 'copy-resources-v2', 'gc-milestone-audit-v1']:
    row = json.loads((root / 'evidence' / (name + '-receipt.json')).read_text())
    assert row['state'] == 'succeeded' and row['exit_code'] == 0, name
    assert sha(root / row['source_path']) == row['source_sha256'], name + ' source'
    artifact = root / row['artifact_path']
    assert sha(artifact) == row['artifact_sha256'], name + ' artifact'
    log = root / 'evidence' / (name + '-log.log')
    assert sha(log) == row['output_sha256'], name + ' log'
    text = log.read_text()
    assert 'sorryAx' not in text, name
    for axioms in re.findall(r'depends on axioms: \[([^]]*)\]', text):
        names = {x.strip() for x in axioms.split(',') if x.strip()}
        assert names <= allowed, (name, names)
    records.append({'job_id': name, 'source': row['source_path'],
                    'source_sha256': row['source_sha256'],
                    'artifact_sha256': row['artifact_sha256'],
                    'host': row['host'], 'exit_code': row['exit_code']})
for path in (root / 'SectorLisp').glob('*.lean'):
    assert not re.search(r'\b(sorry|admit|axiom)\b', path.read_text()), str(path)
lsp = json.loads((root / 'evidence/lean-lsp-probe-v2-receipt.json').read_text())
assert lsp['state'] == 'succeeded' and lsp['exit_code'] == 0
assert sha(root / lsp['source_path']) == lsp['source_sha256']
lsp_log = root / 'evidence/lean-lsp-probe-v2-log.log'
assert sha(lsp_log) == lsp['output_sha256']
summary = json.loads((root / 'evidence/lsp-summary.json').read_text())
log_text = lsp_log.read_text()
assert json.JSONDecoder().raw_decode(log_text[log_text.index('{'):])[0] == summary
assert summary['document_sha256'] == sha(root / 'SectorLisp/LspDemo.lean')
assert summary['goal_after']['goals'] == [] and summary['final_errors'] == 0
assert summary['server_exit_code'] == 0
report = {'interactive_lean_server_verified': True, 'verified_jobs': records, 'upstream_commit': upstream['commit'],
          'local_lean_execution': False, 'binary_verified': False}
(root / 'evidence' / 'verification.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
