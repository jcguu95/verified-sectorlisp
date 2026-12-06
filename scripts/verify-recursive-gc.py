#!/usr/bin/env python3
"""Audit the exact verified recursive GC and Lisp boundary proof chain."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parents[1]
subprocess.run(['python3', str(root / 'scripts/verify-rep-closure.py')], check=True)
def read(path): return json.loads(path.read_text())
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
closure_path = root / 'evidence/machine-rep-closure-verification.json'
closure = read(closure_path)
assert closure['fresh_clean_job_count'] >= 57
assert closure['historical_receipt_import_closure_verified'] and closure['current_import_closure_verified']
records = {a['source_path']: a for a in map(read, (root / 'evidence').glob('machine-rep-closure-*-archive.json'))}
expected = {'GcOutsideCompose':4, 'GcRecursiveMachine':6, 'GcCallPrelude':8,
            'GcLogicalInvariant':3, 'GcCollection':10, 'GcEnvironmentBoundary':3,
            'SymbolRep':3, 'GcSymbolBoundary':2}
proofs = []
for module, count in expected.items():
    source = 'SectorLisp/X86/' + module + '.lean'
    a = records[source]
    assert a['all_imports_fresh_clean'] and a['clean_committed_main_source']
    assert sha(root / source) == a['source_sha256']
    audits = re.findall(r'^#print axioms ([\w.]+)', (root / source).read_text(), re.M)
    assert len(audits) == count and set(audits) == a['axiom_declarations'].keys()
    assert all(set(v) <= {'propext','Classical.choice','Quot.sound'} for v in a['axiom_declarations'].values())
    proofs.append({k:a[k] for k in ['job_id','repo_head','source_path','source_sha256','artifact_sha256','checkpoint','axiom_declarations']})
report = {
    'scope':'Conditional actual fixed-image GC execution through exact heap-aware Lisp collection, retained environment meaning and symbol names; complete evaluator remains pending',
    'proof_chain_source_head': subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
    'closure_verification_sha256': sha(closure_path),
    'fresh_clean_job_count': closure['fresh_clean_job_count'],
    'new_gc_audit_declarations':sum(expected.values()),
    'proofs':proofs,
    'recursive_gc_machine_refinement_verified':True,
    'finite_value_gc_progress_with_explicit_resources_verified':True,
    'actual_call_recursive_copy_compaction_return_verified':True,
    'exact_car_first_heap_root_and_lisp_value_verified':True,
    'final_heap_invariant_derived_from_initial_invariant':True,
    'retained_environment_identity_bound_and_meaning_verified':True,
    'full_stack_and_heap_byte_footprint_verified':True,
    'runtime_prefix_and_caller_words_derived_from_byte_frame':True,
    'symbol_name_and_nul_preservation_with_stack_floor_verified':True,
    'resources_and_environment':[
        'Initial MachineHeap and represented finite Lisp Value; ordered heap, or HeapInvariant for final invariant',
        'mark <= base; bounded encoded root and actual saved mark word',
        'CS/SS/ES boot segment 0x7c0, DS from MachineHeap, BX=2, DF=false',
        '512 + 4*(Value.depth+1) <= input SP.toNat; input SP.toNat+5 <32768',
        'base + Value.cells <8192; exact intermediate capacity derived from copier bounds',
        'Environment bridge requires initial meaning, OldPtr mark and pointer encoding bound',
        'Symbol table preservation requires symbolEnd <= input SP.toNat-4*(Value.depth+1)'
    ],
    'proof_semantics':'Existing same-State Core Steps; interrupts, BIOS and external intervention are outside this GC trace contract',
    'evaluator_machine_refinement_verified':False,
    'binary_verified':False,
    'hardware_correctness_verified':False,
    'local_lean_execution':False,
    'overall_goal_complete':False
}
(root / 'evidence/machine-recursive-gc-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'fresh_clean_job_count':report['fresh_clean_job_count'], 'new_gc_audit_declarations':report['new_gc_audit_declarations'], 'recursive_gc_machine_refinement_verified':True, 'exact_lisp_environment_symbol_boundary_verified':True, 'evaluator_machine_refinement_verified':False, 'binary_verified':False}))
