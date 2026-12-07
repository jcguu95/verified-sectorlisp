#!/usr/bin/env python3
"""Audit the sealed finite general PRINT forward chain without running Lean."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TARGET = 'SectorLisp/X86/PrintArgumentsMachineForward.lean'
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

closure_path = ROOT / 'evidence/machine-rep-closure-verification.json'
closure = json.loads(closure_path.read_text())
assert closure['fresh_clean_job_count'] >= 588
assert closure['current_import_closure_verified']
assert closure['historical_receipt_import_closure_verified']
integration = json.loads((ROOT / 'evidence/print-machine-new-integration.json').read_text())
sources = [row['module'].replace('.', '/') + '.lean' for row in integration['new_targets']]
assert len(sources) == len(set(sources)) == 46
archives = [json.loads(p.read_text()) for p in
            (ROOT / 'evidence').glob('machine-rep-closure-*-archive.json')]
def current_archive(source):
    artifact = ROOT / ('.lake/build/lib/lean/' + source.removesuffix('.lean') + '.olean')
    candidates = [a for a in archives if a['source_path'] == source
                  and a['job_id'] not in closure['superseded_historical_archives_preserved']
                  and a['source_sha256'] == sha(ROOT / source)
                  and a['artifact_sha256'] == sha(artifact)]
    assert len(candidates) == 1, (source, len(candidates))
    a = candidates[0]
    assert a['all_imports_fresh_clean'] and a['clean_committed_main_source']
    names = re.findall(r'^#print axioms ([\w.]+)', (ROOT / source).read_text(), re.M)
    assert set(names) == a['axiom_declarations'].keys()
    assert all(set(v) <= {'propext', 'Classical.choice', 'Quot.sound'}
               for v in a['axiom_declarations'].values())
    return a

visited = set()
def visit(source):
    if source in visited:
        return
    visited.add(source)
    for module in re.findall(r'^import\s+(SectorLisp(?:\.[\w]+)*)',
                             (ROOT / source).read_text(), re.M):
        visit(module.replace('.', '/') + '.lean')
visit(TARGET)
assert len(visited) == 134 and set(sources) <= visited
for source in sorted(visited):
    current_archive(source)
proofs = [current_archive(source) for source in sources]
assert sum(len(a['axiom_declarations']) for a in proofs) == 138
root_archive = current_archive(TARGET)
assert len(root_archive['axiom_declarations']) == 2
report = {
    'scope': 'Finite general PRINT159 constructive forward refinement with explicit typed heap, names, stack budget and independent firmware ABI',
    'source_head': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
    'closure_verification_sha256': sha(closure_path),
    'fresh_clean_job_count': closure['fresh_clean_job_count'],
    'new_chain_modules': 46, 'new_chain_audit_declarations': 138,
    'root_dfs_modules': 134, 'root_job_id': root_archive['job_id'],
    'root_audit_declarations': root_archive['axiom_declarations'],
    'all_current_dfs_sources_and_artifacts_exact': True,
    'finite_general_print_constructive_forward_verified': True,
    'recursive_child_machine_hypotheses_discharged': True,
    'exact_raw_ax_dx_event_order_caller_and_heap_post_verified': True,
    'arguments_return_di_equals_original_si_verified': True,
    'initial_resource_and_firmware_conditions_explicit': True,
    'arbitrary_general_print_observed_path_backward_verified': False,
    'general_mutual_evaluator_machine_refinement_verified': False,
    'recursive_gc_machine_refinement_verified': False,
    'fixed_binary_verified': False, 'physical_bios_hardware_refinement_verified': False,
    'local_lean_execution': False,
    'proofs': [{k: a[k] for k in ['job_id', 'repo_head', 'source_path',
               'source_sha256', 'artifact_sha256', 'checkpoint', 'axiom_declarations']}
               for a in proofs],
}
(ROOT / 'evidence/print-mutual-verification.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({k: v for k, v in report.items() if k != 'proofs'}, indent=2))
