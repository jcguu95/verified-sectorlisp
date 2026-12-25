#!/usr/bin/env python3
"""Verify local sources and downloaded artifacts against successful remote host receipts."""
import hashlib
import json
import re
import subprocess
from pathlib import Path
from git_blob_reader import GitBlobReader
from machine_evidence import verify_historical, ARCHIVES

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
             'right-example-v1', 'gc-trace-v1', 'mixed-gc-v2', 'gc-bounds-r1-v2',
             'mixed-example-r1-v2', 'gc-policy-r1-v2', 'gc-int32-r1-v1',
             'gc-finite-r1-v2', 'eval-heap-r1-v4', 'heap-compact-r1-v1',
             'gc-boundary-r1-v1', 'gc-boundary-example-r1-v2',
             'logical-gc-r1-v1', 'lisp-semantics-r1-v2', 'lisp-basic-r1-v1',
             'logical-properties-r1-v2', 'eval-invariant-r1-v3',
             'word-memory-r1-v2', 'word-procedures-r1-v2', 'word-basic-r1-v1',
             'word-refinement-r1-v2', 'word-example-r1-v4', 'atom-bounds-r1-v1',
             'eval-atoms-r1-v1', 'heap-tree-bounds-r1-v2', 'gc-heap-budget-r1-v3',
             'word-atoms-r1-v1', 'allocation-meter-r1-v1', 'metered-word-r1-v1',
             'word-meter-bounds-r1-v1', 'meter-coverage-r1-v1', 'meter-example-r1-v1',
             'gc-actual-bounds-r1-v1', 'move-events-r1-v2', 'word-access-bounds-r1-v2',
             'gc-move-checks-r1-v2', 'meter-budgets-r1-v2', 'access-helpers-r1-v2',
             'access-run-r1-v1', 'access-checks-r1-v1', 'access-alloc-checks-r1-v2',
             'machine-bytes-r1-v1', 'machine-state-r1-v1', 'machine-core-r1-v1',
             'machine-core-audit-r1-v1', 'machine-memory-r1-v2',
             'machine-loaded-code-r1-v3', 'machine-cons-r1-v2', 'machine-cons-audit-r1-v1',
             'machine-heap-rep-r1-v2', 'machine-heap-rep-audit-r1-v1',
             'machine-gc-core-r1-v1', 'machine-gc-loaded-r1-v1',
             'machine-gc-cons-r1-v1', 'machine-gc-heap-r1-v1',
             'machine-gc-stop-r1-v3', 'machine-gc-audit-r1-v1',
             'machine-gc-staging-r1-v2', 'machine-gc-stack-r1-v2',
             'machine-runtime-code-r1-v2', 'machine-gc-enter-r1-v2',
             'machine-gc-frames-r1-v4', 'machine-runtime-gc-r1-v1',
             'machine-forward-bytes-r1-v3', 'machine-gc-move-bytes-r1-v2',
             'machine-gc-continue-r1-v2', 'machine-gc-finish-r1-v2',
             'machine-byte-alu-r1-v1', 'machine-gc-footprint-r1-v2']:
    row = json.loads((root / 'evidence' / (name + '-receipt.json')).read_text())
    assert row['state'] == 'succeeded' and row['exit_code'] == 0, name
    if name in ARCHIVES:
        verify_historical(row, ARCHIVES[name])
    else:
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
for path in [root / 'SectorLisp.lean', *(root / 'SectorLisp').rglob('*.lean')]:
    assert not re.search(r'\b(sorry|admit|axiom)\b', path.read_text()), str(path)
def verify_axiom_audit(filename, expected):
    audit = json.loads((root / 'evidence' / filename).read_text())
    assert {r['job_id'] for r in audit} == expected
    for row in audit:
        receipt = json.loads((root / 'evidence' / (row['job_id'] + '-receipt.json')).read_text())
        assert row['receipt_repo_head'] == receipt['repo_head']
        for field in ('source_sha256', 'artifact_sha256'):
            assert row[field] == receipt[field]
        assert row['log_sha256'] == receipt['output_sha256']
        log_text = (root / 'evidence' / (row['job_id'] + '-log.log')).read_text()
        declarations = []
        for theorem, dependencies in re.findall(
                r"'([^']+)' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)", log_text):
            names = re.findall(r'\[([^\]]*)\]', dependencies)
            declarations.append({'theorem': theorem, 'axioms': names[0].split(', ') if names else []})
        assert declarations and declarations == row['declarations']
        assert all(set(d['axioms']) <= allowed for d in declarations)

verify_axiom_audit('machine-cons-axiom-audit.json', {
    'machine-memory-r1-v2', 'machine-loaded-code-r1-v3',
    'machine-cons-r1-v2', 'machine-cons-audit-r1-v1'})
verify_axiom_audit('machine-heap-axiom-audit.json', {
    'machine-heap-rep-r1-v2', 'machine-heap-rep-audit-r1-v1'})
verify_axiom_audit('machine-gc-axiom-audit.json', {
    'machine-gc-core-r1-v1', 'machine-gc-loaded-r1-v1',
    'machine-gc-cons-r1-v1', 'machine-gc-heap-r1-v1',
    'machine-gc-stop-r1-v3', 'machine-gc-audit-r1-v1'})
for prefix in ['machine-gc-staging', 'machine-gc-stack', 'machine-runtime-code',
               'machine-gc-enter', 'machine-gc-frames', 'machine-runtime-gc', 'machine-forward-bytes',
               'machine-gc-move-bytes','machine-gc-continue','machine-gc-finish','machine-byte-alu','machine-gc-footprint']:
    phase_archive = json.loads((root / 'evidence' / (prefix + '-artifact-archive.json')).read_text())
    verify_axiom_audit(prefix + '-axiom-audit.json', {a['job_id'] for a in phase_archive['artifacts']})

verify_axiom_audit('gc-policy-int32-axiom-audit.json', {
    'gc-policy-r1-v2', 'gc-int32-r1-v1', 'gc-finite-r1-v2', 'gc-finite-audit-r1-v1'})
verify_axiom_audit('eval-heap-axiom-audit.json', {
    'eval-heap-r1-v4', 'heap-compact-r1-v1', 'gc-boundary-r1-v1',
    'gc-boundary-example-r1-v2', 'eval-heap-audit-r1-v1'})
verify_axiom_audit('lisp-eval-axiom-audit.json', {
    'logical-gc-r1-v1', 'lisp-semantics-r1-v2', 'lisp-basic-r1-v1',
    'logical-properties-r1-v2', 'eval-invariant-r1-v3', 'lisp-eval-audit-r1-v1'})
word_jobs = {'word-memory-r1-v2', 'word-procedures-r1-v2', 'word-basic-r1-v1',
             'word-refinement-r1-v2', 'word-example-r1-v4', 'word-eval-audit-r1-v1'}
verify_axiom_audit('word-eval-axiom-audit.json', word_jobs)
word_archive = json.loads((root / 'evidence/word-eval-artifact-archive.json').read_text())
assert {r['job_id'] for r in word_archive['artifacts']} == word_jobs
for row in word_archive['artifacts']:
    receipt = json.loads((root / 'evidence' / (row['job_id'] + '-receipt.json')).read_text())
    assert sha(root / row['path']) == row['sha256'] == receipt['artifact_sha256']
word_bundle = word_archive['source_bundle']
assert sha(root / word_bundle['path']) == word_bundle['sha256']
assert subprocess.check_output(['git', 'bundle', 'list-heads', word_bundle['path']], cwd=root,
                               text=True).strip() == word_bundle['heads']
resource_jobs = {'atom-bounds-r1-v1', 'eval-atoms-r1-v1', 'heap-tree-bounds-r1-v2',
                 'gc-heap-budget-r1-v3', 'word-atoms-r1-v1', 'eval-resources-audit-r1-v1'}
verify_axiom_audit('eval-resources-axiom-audit.json', resource_jobs)
resource_archive = json.loads((root / 'evidence/eval-resources-artifact-archive.json').read_text())
assert {r['job_id'] for r in resource_archive['artifacts']} == resource_jobs
for row in resource_archive['artifacts']:
    receipt = json.loads((root / 'evidence' / (row['job_id'] + '-receipt.json')).read_text())
    assert sha(root / row['path']) == row['sha256'] == receipt['artifact_sha256']
resource_bundle = resource_archive['source_bundle']
assert sha(root / resource_bundle['path']) == resource_bundle['sha256']
assert subprocess.check_output(['git', 'bundle', 'list-heads', resource_bundle['path']], cwd=root,
                               text=True).strip() == resource_bundle['heads']
meter_jobs = {'allocation-meter-r1-v1', 'metered-word-r1-v1', 'word-meter-bounds-r1-v1',
              'meter-coverage-r1-v1', 'meter-example-r1-v1', 'allocation-meter-audit-r1-v1'}
verify_axiom_audit('allocation-meter-axiom-audit.json', meter_jobs)
meter_archive = json.loads((root / 'evidence/allocation-meter-artifact-archive.json').read_text())
assert {r['job_id'] for r in meter_archive['artifacts']} == meter_jobs
for row in meter_archive['artifacts']:
    receipt = json.loads((root / 'evidence' / (row['job_id'] + '-receipt.json')).read_text())
    assert sha(root / row['path']) == row['sha256'] == receipt['artifact_sha256']
meter_bundle = meter_archive['source_bundle']
assert sha(root / meter_bundle['path']) == meter_bundle['sha256']
assert subprocess.check_output(['git', 'bundle', 'list-heads', meter_bundle['path']], cwd=root,
                               text=True).strip() == meter_bundle['heads']
access_jobs = {'gc-actual-bounds-r1-v1', 'move-events-r1-v2', 'word-access-bounds-r1-v2',
               'gc-move-checks-r1-v2', 'meter-budgets-r1-v2', 'actual-access-audit-r1-v1'}
verify_axiom_audit('actual-access-axiom-audit.json', access_jobs)
access_archive = json.loads((root / 'evidence/actual-access-artifact-archive.json').read_text())
assert {r['job_id'] for r in access_archive['artifacts']} == access_jobs
for row in access_archive['artifacts']:
    receipt = json.loads((root / 'evidence' / (row['job_id'] + '-receipt.json')).read_text())
    assert sha(root / row['path']) == row['sha256'] == receipt['artifact_sha256']
access_bundle = access_archive['source_bundle']
assert sha(root / access_bundle['path']) == access_bundle['sha256']
assert subprocess.check_output(['git', 'bundle', 'list-heads', access_bundle['path']], cwd=root,
                               text=True).strip() == access_bundle['heads']
new_archive = json.loads((root / 'evidence/lisp-eval-artifact-archive.json').read_text())
assert {r['job_id'] for r in new_archive['artifacts']} == {
    'logical-gc-r1-v1', 'lisp-semantics-r1-v2', 'lisp-basic-r1-v1',
    'logical-properties-r1-v2', 'eval-invariant-r1-v3', 'lisp-eval-audit-r1-v1'}
for row in new_archive['artifacts']:
    receipt = json.loads((root / 'evidence' / (row['job_id'] + '-receipt.json')).read_text())
    assert sha(root / row['path']) == row['sha256'] == receipt['artifact_sha256']
new_bundle = new_archive['source_bundle']
assert sha(root / new_bundle['path']) == new_bundle['sha256']
assert subprocess.check_output(['git', 'bundle', 'list-heads', new_bundle['path']], cwd=root,
                               text=True).strip() == new_bundle['heads']
archive = json.loads((root / 'evidence/eval-heap-artifact-archive.json').read_text())
assert {r['job_id'] for r in archive['artifacts']} == {
    'eval-heap-r1-v4', 'heap-compact-r1-v1', 'gc-boundary-r1-v1',
    'gc-boundary-example-r1-v2', 'eval-heap-audit-r1-v1'}
for row in archive['artifacts']:
    receipt = json.loads((root / 'evidence' / (row['job_id'] + '-receipt.json')).read_text())
    assert sha(root / row['path']) == row['sha256'] == receipt['artifact_sha256']
bundle = archive['source_bundle']
assert sha(root / bundle['path']) == bundle['sha256']
assert subprocess.check_output(['git', 'bundle', 'list-heads', bundle['path']], cwd=root,
                               text=True).strip() == bundle['heads']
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
recovery = json.loads((root / 'evidence/recovery-r1-verification.json').read_text())
admission = json.loads((root / 'evidence/recovery-r1-admission.json').read_text())
assert admission['session'] == recovery['session'] and admission['generation'] == recovery['generation']
assert admission['current']['host'] == recovery['host']
assert admission['current']['placement_token'] == recovery['placement_token']
assert admission['current']['placement_state'] == 'READY'
assert admission['current']['readiness_evidence'] == 'project-verification-sha256:' + sha(root / 'evidence/recovery-r1-verification.json')
assert recovery['checks'] == dict.fromkeys(['source', 'checkpoint', 'artifacts', 'environment', 'old_jobs'], True)
assert recovery['environment']['expected'] == recovery['environment']['observed']
assert recovery['environment']['expected']['runtime'] == 'lean-4.35.0-rc3'
assert recovery['environment']['expected']['dependencies']['Std'] == 'runtime-archive-sha256:1526de16c0496f16b46a168f26c990af4e3796505273c3342fec17d72d763997'
assert not recovery['old_jobs']['replay']
assert recovery['old_jobs']['disposition'] == 'independent_work_only'
snapshot = recovery['verifier'].removeprefix('sector-lisp-source-receipt-recovery-')
assert re.fullmatch('[0-9a-f]{40}', snapshot)
source_manifest = GitBlobReader(root).read_verification_input(snapshot, 'source-pins.sha256')
assert hashlib.sha256(source_manifest).hexdigest() == recovery['source_manifest_sha256']
artifact_manifest = root / 'evidence/recovery-r1-artifacts.sha256'
assert sha(artifact_manifest) == recovery['artifacts_manifest_sha256']
receipts = [json.loads(p.read_text()) for p in (root / 'evidence').glob('*-receipt.json')]
for line in artifact_manifest.read_text().splitlines():
    artifact_hash, artifact_path = line.split()
    matching = [r for r in receipts if r.get('state') == 'succeeded'
                and r.get('artifact_path') == artifact_path and r.get('artifact_sha256') == artifact_hash]
    assert matching
    assert any(hashlib.sha256(subprocess.check_output(
        ['git', 'show', snapshot + ':' + r['source_path']], cwd=root)).hexdigest()
        == r['source_sha256'] for r in matching)
assert 'REMOTE_SESSION_READY session=' + recovery['session'] in (root / 'evidence/recovery-r1-setup.log').read_text()
report = {'isolated_recovery_verified': True, 'interactive_wordmove_proof_verified': True, 'interactive_lean_server_verified': True, 'verified_jobs': records, 'upstream_commit': upstream['commit'],
          'recursive_word_collector_verified': True,
          'verified_recursive_argument_orders': ['car_before_cdr', 'cdr_before_car'],
          'mixed_recursive_order_verified': True,
          'mixed_order_policy_totality_verified': True,
          'gc_per_access_ram_verified': True,
          'parameterized_gc_frame_budget_verified': True,
          'gc_integer_value_bounds_verified': True,
          'evaluator_heap_gc_boundary_verified': True,
          'heap_aware_lisp_model_verified': True,
          'lisp_evaluator_invariants_verified': True,
          'word_evaluator_refinement_verified': True,
          'evaluator_atom_bound_preservation_verified': True,
          'heap_frontier_tree_bounds_verified': True,
          'heap_derived_gc_totality_budget_verified': True,
          'gc_move_ram_bounds_verified': True,
          'gc_actual_scratch_integer_bounds_verified': True,
          'traced_move_values_verified': True,
          'derived_gc_move_event_bounds_verified': True,
          'live_word_field_cons_checks_verified': True,
          'residual_evaluator_budget_verified': True,
          'whole_evaluator_resource_budget_verified': False,
          'metered_word_erasure_verified': True,
          'metered_word_coverage_verified': True,
          'cumulative_evaluator_frontier_bounds_verified': True,
          'evaluator_semantics_verified': False, 'symbols_io_verified': False,
          'c_compiler_verified': False, 'recursion_stack_verified': False,
          'fixed_8086_binary_pinned': True, 'cons_opcode_decoding_kernel_checked': True,
          'machine_loaded_code_fetch_kernel_checked': True,
          'machine_cons_six_steps_kernel_checked': True,
          'machine_cons_resource_separation_derived': True,
          'machine_cons_fields_return_and_frame_kernel_checked': True,
          'machine_four_byte_heap_representation_defined': True,
          'machine_cons_lisp_alloc_refinement_verified': True,
          'machine_gc_body_opcode_rules_kernel_checked': True,
          'machine_gc_atom_old_cell_four_steps_kernel_checked': True,
          'machine_gc_branch_derived_from_lisp_encoding': True,
          'machine_gc_return_word_bounds_kernel_checked': True,
          'machine_staged_gc_heap_cons_refinement_verified': True,
          'machine_gc_adjustment_tail_three_steps_kernel_checked': True,
          'machine_gc_stack_store_heap_code_frames_derived': True,
          'machine_gc_push_call_heap_code_preservation_kernel_checked': True,
          'machine_recursive_gc_refinement_verified': False,
          'machine_forward_byte_move_refinement_verified': False,
          'machine_architectural_specification_audited': False,
          'machine_instruction_subset_complete': False, 'machine_cons_refinement_verified': True,
          'local_lean_execution': False, 'binary_verified': False}
(root / 'evidence' / 'verification.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
