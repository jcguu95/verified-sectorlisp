#!/usr/bin/env python3
"""Verify immutable receipt-bound GC proof closures; never execute Lean."""
import hashlib
import io
import tarfile
import json
import re
import subprocess
import sys
from pathlib import Path

root=Path(__file__).resolve().parents[1]
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def read(name): return json.loads((root/name).read_text())
allowed={'propext','Classical.choice','Quot.sound'}
prefix=sys.argv[1] if len(sys.argv)>1 else 'machine-gc-staging'
assert prefix in {'machine-gc-staging','machine-gc-stack','machine-runtime-code','machine-gc-enter','machine-gc-frames','machine-runtime-gc','machine-forward-bytes','machine-gc-move-bytes','machine-gc-continue','machine-gc-finish','machine-byte-alu','machine-gc-footprint','machine-gc-recursion-frames'}
archive=read('evidence/'+prefix+'-artifact-archive.json')
main=read('evidence/'+archive['main_job']+'-receipt.json')
snapshot_tar=subprocess.check_output(['git','archive',main['repo_head'],'SectorLisp'],cwd=root)
with tarfile.open(fileobj=io.BytesIO(snapshot_tar)) as source_archive:
    snapshot_files={m.name:source_archive.extractfile(m).read()
                    for m in source_archive.getmembers() if m.isfile() and m.name.endswith('.lean')}
def snapshot_source(path):
    return snapshot_files[path].decode()

def closure(path,seen):
    if path in seen:return
    seen.add(path)
    for name in re.findall(r'^import (SectorLisp[^\s]+)',snapshot_source(path),re.M):
        closure(name.replace('.','/')+'.lean',seen)
sources=set()
closure(main['source_path'],sources)
assert sources=={a['source_path'] for a in archive['artifacts']}
records=[]
current_closure=True
for a in archive['artifacts']:
    r=read('evidence/'+a['job_id']+'-receipt.json')
    assert r['state']=='succeeded' and r['exit_code']==0
    assert r['source_path']==a['source_path']
    source_text=snapshot_source(r['source_path'])
    assert hashlib.sha256(snapshot_source(r['source_path']).encode()).hexdigest()==a['source_sha256']==r['source_sha256']
    current_closure=current_closure and sha(root/r['source_path'])==r['source_sha256']

    assert sha(root/a['path'])==a['sha256']==r['artifact_sha256']
    current_closure=current_closure and sha(root/r['artifact_path'])==r['artifact_sha256']
    text=(root/('evidence/'+a['job_id']+'-log.log')).read_text()
    assert sha(root/('evidence/'+a['job_id']+'-log.log'))==r['output_sha256']
    assert 'sorryAx' not in text and 'error:' not in text
    declarations=[]
    for theorem,deps in re.findall(r"'([^']+)' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)",text):
        ns=re.findall(r'\[([^\]]*)\]',deps)
        names=ns[0].split(', ') if ns else []
        assert set(names)<=allowed
        declarations.append({'theorem':theorem,'axioms':names})
    requested=re.findall(r'^#print axioms ([\w.]+)',source_text,re.M)
    assert set(requested)<={d['theorem'] for d in declarations},a['job_id']
    assert not re.search(r'\b(sorry|admit|axiom)\b',source_text)
    records.append({'job_id':a['job_id'],'receipt_repo_head':r['repo_head'],
        'retained_source_snapshot_repo_head':main['repo_head'],
        'receipt_worktree_status_sha256':r['worktree_status_sha256'],
        'source_sha256':r['source_sha256'],'artifact_sha256':r['artifact_sha256'],
        'log_sha256':r['output_sha256'],'declarations':declarations})
b=archive['source_bundle']
assert sha(root/b['path'])==b['sha256']
assert subprocess.check_output(['git','bundle','list-heads',b['path']],cwd=root,text=True).strip()==b['heads']
assert b['heads']==main['repo_head']+' HEAD'
for a in archive['artifacts']:
    data=snapshot_files[a['source_path']]
    assert hashlib.sha256(data).hexdigest()==a['source_sha256']
mainRecords=next(r for r in records if r['job_id']==archive['main_job'])['declarations']
assert len(mainRecords)=={'machine-gc-staging':18,'machine-gc-stack':17,'machine-runtime-code':8,'machine-gc-enter':8,'machine-gc-frames':6,'machine-runtime-gc':11,'machine-forward-bytes':16,'machine-gc-move-bytes':5,'machine-gc-continue':10,'machine-gc-finish':8,'machine-byte-alu':13,'machine-gc-footprint':5,'machine-gc-recursion-frames':13}[prefix]
(root/('evidence/'+prefix+'-axiom-audit.json')).write_text(json.dumps(records,indent=2)+'\n')
report={'fixed_binary_sha256':sha(root/'machine/sectorlisp.bin'),
'historical_receipt_import_closure_verified':True,
'current_import_closure_verified':current_closure,
'artifact_source_binding':'immutable committed main-receipt source bundle; exact source SHA matches each import receipt, including early receipts with uncommitted worktrees',
'active_artifact_use_requires_rechecking_changed_dependency_closure':True,'archived_artifacts':len(records),
'main_job':archive['main_job'],'main_axiom_declaration_records':len(mainRecords),
'recursive_gc_machine_refinement_verified':False,
'forward_byte_move_machine_refinement_verified':False,
'whole_gc_resource_bounds_verified':False,
'evaluator_machine_refinement_verified':False,
'architectural_specification_audited':False,'symbols_io_bios_verified':False,
'binary_verified':False,'local_lean_execution':False}
if prefix=='machine-gc-staging':
    report.update({'original_source_fields_unadjusted':True,'scratch_fields_preadjusted':True,
    'initial_staged_heap_from_machine_heap_kernel_checked':True,
    'actual_cons_preserves_staged_heap_kernel_checked':True,
    'mapped_pointer_bounds_kernel_checked':True,
    'actual_sub_add_ret_three_fetched_steps_kernel_checked':True,
    'word_arithmetic_equals_logical_renumbering_kernel_checked':True,
    'adjustment_tail_and_old_return_preserve_staged_heap_kernel_checked':True,
    'contract':'StagedHeap; actual Cons layout and capacity; encoded child pointers allowed in old/scratch region; adjustment starts at IP=324 with scratch AX, base SI, mark DX and loaded fixed code'})
elif prefix=='machine-gc-stack':
    report.update({'stack_store_code_and_heap_separation_derived':True,
    'stack_store_preserves_staged_heap_kernel_checked':True,
    'caller_upper_byte_frame_kernel_checked':True,
    'stack_word_readback_kernel_checked':True,
    'stack_decrement_no_wrap_kernel_checked':True,
    'actual_push_call_preserve_staged_heap_and_code_kernel_checked':True,
    'contract':'StackWordLayout: boot CS/SS, stack store offset >=512 and offset+1<32768; StagedHeap: boot DS and allocated fields below next<8192; decrement:512+d<=SP and SP+1<32768'})
elif prefix=='machine-runtime-code':
    report.update({'executable_prefix_defined':471,
    'bounded_symbol_byte_store_preserves_prefix_kernel_checked':True,
    'consumed_fetch_prefix_kernel_checked':True,
    'decoder_suffix_independence_implies_actual_step_kernel_checked':True,
    'final_ret468_one_byte_step_kernel_checked':True,
    'image_symbol_boundary_bytes_kernel_checked':True,
    'complete_intern_scan_machine_refinement_verified':False,
    'contract':'RuntimeCodeLoaded fixes offsets <471; consumed count<=6 and offset+count<=471; decoder certificate holds for every suffix; symbol stores use boot CS/DS and offset in [471,32768)'})
elif prefix=='machine-gc-enter':
    report.update({'gc_new_cell_branch_derived_from_encoding':True,
    'gc_car_call_five_fetched_steps_kernel_checked':True,
    'gc_car_call_preserves_staged_heap_and_code_kernel_checked':True,
    'gc_car_call_entry_root_and_stack_kernel_checked':True,
    'contract':'StagedHeap, fixed code loaded, IP304, source cell in [mark,base), root DI and mark DX encoded, boot CS/SS, BX2,516<=SP and SP+1<32768'})
elif prefix=='machine-gc-frames':
    report.update({'gc_car_call_register_segment_frames_kernel_checked':True,
    'stack_word_separation_from_decrements_kernel_checked':True,
    'gc_car_call_exact_two_word_writes_kernel_checked':True,
    'gc_child_return_word_315_kernel_checked':True,
    'gc_saved_cdr_word_kernel_checked':True,
    'gc_parent_return_word_preservation_kernel_checked':True,
    'contract':'Same new-cell car-call contract as GcEnter; saved words derive from actual PUSH/CALL writes and bounded stack offsets'})
elif prefix=='machine-runtime-gc':
    report.update({'gc_procedure_fetches_require_only_runtime_prefix471':True,
    'cons_six_runtime_steps_kernel_checked':True,
    'gc_old_four_runtime_steps_kernel_checked':True,
    'gc_adjustment_three_runtime_steps_kernel_checked':True,
    'gc_new_cell_car_call_five_runtime_steps_kernel_checked':True,
    'runtime_prefix_preserved_by_actual_heap_stack_writes':True,
    'contract':'RuntimeCodeLoaded fixes only offsets<471; same concrete ConsSpace/StagedHeap/stack resources as the retained strong-image checkpoints; symbol tail is unconstrained'})
elif prefix=='machine-forward-bytes':
    report.update({'forward_byte_copy_overlap_snapshot_kernel_checked':True,
    'forward_byte_copy_destination_frame_kernel_checked':True,
    'architectural_rep_data_loop_matches_forward_byte_copy':True,
    'rep_data_loop_exact_si_di_cx_kernel_checked':True,
    'rep_data_loop_word_copy_and_byte_frame_kernel_checked':True,
    'movsb_rep_opcode_decoder_executor_connected':False,
    'contract':'Shared CPU State/20-bit byte RAM; DF=false, boot DS/ES, SI+CX<65536 and DI+CX<65536; DI<=SI for input-snapshot copying; instruction IP advancement/opcode wiring still required'})
elif prefix=='machine-gc-move-bytes':
    report.update({'scratch_fields_forward_byte_move_kernel_checked':True,
    'retained_old_fields_byte_frame_kernel_checked':True,
    'staged_heap_to_compacted_machine_heap_kernel_checked':True,
    'copy_geometry_accepts_overlap':True,
    'movsb_rep_opcode_decoder_executor_connected':False,
    'contract':'StagedHeap at base+count; mark<=base; capacity<8192; OldClosed retained old cells; actual forwardCopyBytes memory equality plus DS preservation and CX frontier update'})
elif prefix=='machine-gc-continue':
    report.update({'cdr_call_three_fetched_steps_kernel_checked':True,
    'cdr_call_saved_car_and_return320_derived':True,
    'cdr_call_caller_byte_frame_kernel_checked':True,
    'logical_copy_source_prefix_frame_kernel_checked':True,
    'staged_all_address_freshness_and_region_closure_kernel_checked':True,
    'contract':'Runtime471; IP315; Stage; CS/SS boot;514<=SP and SP+3<32768; current saved-cdr word is POP input, its recursive preservation remains a whole-recursion obligation'})
elif prefix=='machine-gc-finish':
    report.update({'finish_eleven_fetched_steps_kernel_checked':True,
    'finish_actual_cons_allocates_staged_logical_pair':True,
    'finish_ax_adjustment_equals_logical_renumbering':True,
    'finish_caller_byte_and_return_word_frames_derived':True,
    'contract':'Runtime471; IP320; Stage; bounded saved mapped-car word/AX-cdr from child results; one scratch cell room; explicit stack resources and SI/base DX/mark'})
elif prefix=='machine-byte-alu':
    report.update({'byte_register_half_read_write_kernel_checked':True,
    'byte_add_sub_cmp_defined_status_flags_kernel_checked':True,
    'byte_alu_preserves_memory_segments_control_flags':True,
    'byte_alu_opcode_decoder_executor_connected':False,
    'contract':'Shared State byte register halves; exact ADD/SUB/CMP eight-bit result and six defined flags; no TEST/XOR undefined-AF treatment; Core wiring remains required'})
elif prefix=='machine-gc-footprint':
    report.update({'word_store_both_sides_byte_frame_kernel_checked':True,
    'stack_store_lower_and_upper_byte_frames_kernel_checked':True,
    'cons_exact_four_byte_interval_frame_kernel_checked':True,
    'contract':'Concrete StackWordLayout/ConsLayout; two-sided half-open physical write intervals; lower symbol bytes protected when symbolEnd<=stackFloor; full recursive footprint remains required'})
else:
    report.update({'recursive_postcondition_interface_defined':True,
    'old_runtime_path_full_postcondition_kernel_checked':True,
    'gc_phase_two_sided_byte_intervals_kernel_checked':True,
    'gc_direction_flag_and_environment_frames_kernel_checked':True,
    'caller_words_reconstructed_from_byte_frames':True,
    'symbol_and_source_bytes_follow_from_full_postcondition_frame':True,
    'contract':'Full two-interval GC footprint is a postcondition to be derived by whole recursion; old path and exact car/cdr/finish local intervals checked; full recursive induction not yet proved'})
(root/('evidence/'+prefix+'-verification.json')).write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
