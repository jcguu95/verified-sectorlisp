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
for name in ['gc-model-v1', 'executable-copy-v1', 'copy-resources-v2', 'c-word-move-v2',
             'c-staging-layout-v2', 'c-staging-example-v1', 'copy-region-v1',
             'recursive-gc-v2', 'recursive-example-v1', 'gc-mirror-v1', 'right-gc-v1',
             'right-example-v1', 'both-orders-audit-v1']:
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
for path in [root / 'SectorLisp.lean', *(root / 'SectorLisp').glob('*.lean')]:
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
interactive = json.loads((root / 'evidence/wordmove-interactive-v2-receipt.json').read_text())
assert interactive['state'] == 'succeeded' and interactive['exit_code'] == 0
assert sha(root / interactive['source_path']) == interactive['source_sha256']
interactive_log = root / 'evidence/wordmove-interactive-v2-log.log'
assert sha(interactive_log) == interactive['output_sha256']
final_step = json.loads((root / 'evidence/interactive-wordmove-v2-step-1.json').read_text())
rows = [json.loads(line) for line in interactive_log.read_text().splitlines() if line.startswith('{')]
assert final_step == next(r for r in rows if r.get('step') == 1)
assert final_step['source_sha256'] == sha(root / 'SectorLisp/WordMove.lean')
assert final_step['goal']['goals'] == []
assert not any(d.get('severity') == 1 for d in final_step['diagnostics'])
assert any(r.get('interactive_session_complete') and r['server_exit_code'] == 0 for r in rows)
report = {'interactive_wordmove_proof_verified': True, 'interactive_lean_server_verified': True, 'verified_jobs': records, 'upstream_commit': upstream['commit'],
          'recursive_word_collector_verified': True,
          'verified_recursive_argument_orders': ['car_before_cdr', 'cdr_before_car'],
          'mixed_recursive_order_verified': False,
          'c_compiler_verified': False, 'recursion_stack_verified': False,
          'local_lean_execution': False, 'binary_verified': False}
(root / 'evidence' / 'verification.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
