import SectorLisp.GC
import SectorLisp.Copy
import SectorLisp.Resources
import SectorLisp.WordMove
import SectorLisp.Staging
import SectorLisp.StagingExample
import SectorLisp.CopyRegion
import SectorLisp.RecursiveGC
import SectorLisp.RecursiveExample
import SectorLisp.RightGC
import SectorLisp.RightExample
import SectorLisp.MixedGC
import SectorLisp.GcBounds
import SectorLisp.MixedExample
import SectorLisp.GcPolicy
import SectorLisp.GcInt32
import SectorLisp.GcFinite
import SectorLisp.EvalHeap
import SectorLisp.HeapCompact
import SectorLisp.GcBoundary
import SectorLisp.GcBoundaryExample
import SectorLisp.LogicalGc
import SectorLisp.LispSemantics
import SectorLisp.LispBasic
import SectorLisp.LogicalProperties
import SectorLisp.EvalInvariant

#print axioms SectorLisp.collect_preserves
#print axioms SectorLisp.collect_frame
#print axioms SectorLisp.relocation_preserves
#print axioms SectorLisp.represents_unique
#print axioms SectorLisp.copy_collect
#print axioms SectorLisp.copy_preserves
#print axioms SectorLisp.copy_shared_runs
#print axioms SectorLisp.copied_shared_represents
#print axioms SectorLisp.sharing_not_preserved
#print axioms SectorLisp.copy_complete

#print axioms SectorLisp.C.move_word
#print axioms SectorLisp.C.move_snapshot
#print axioms SectorLisp.C.move_loop
#print axioms SectorLisp.C.staging_preserves
#print axioms SectorLisp.C.staging_ram_bounds
#print axioms SectorLisp.C.staging_int32_safe
#print axioms SectorLisp.C.shared_after_physical_move
#print axioms SectorLisp.C.copy_region_represents
#print axioms SectorLisp.C.wordGc_refines
#print axioms SectorLisp.C.collector_then_move
#print axioms SectorLisp.C.wordGc_complete_preserves
#print axioms SectorLisp.C.shared_wordGc_runs
#print axioms SectorLisp.C.shared_recursive_then_move
#print axioms SectorLisp.C.wordGcRight_refines
#print axioms SectorLisp.C.right_collector_then_move
#print axioms SectorLisp.C.wordGcRight_complete_preserves
#print axioms SectorLisp.C.shared_right_wordGc_runs
#print axioms SectorLisp.C.shared_right_then_move
#print axioms SectorLisp.C.shared_order_comparison
#print axioms SectorLisp.C.mixed_gc_refines
#print axioms SectorLisp.C.mixed_gc_then_move
#print axioms SectorLisp.C.gc_run_ram_bounds
#print axioms SectorLisp.C.gcRun_primitive_frame_bound
#print axioms SectorLisp.C.gc_run_stack_bytes
#print axioms SectorLisp.C.mixed_shared_run
#print axioms SectorLisp.C.mixed_shared_then_move
#print axioms SectorLisp.C.mixed_shared_ram
#print axioms SectorLisp.C.policy_carFirst
#print axioms SectorLisp.C.policy_cdrFirst
#print axioms SectorLisp.C.policy_complete_trace
#print axioms SectorLisp.C.policy_gc_total_preserves
#print axioms SectorLisp.C.checked_gc_erases
#print axioms SectorLisp.C.checked_gc_events
#print axioms SectorLisp.C.checked_gc_output
#print axioms SectorLisp.C.checked_gc_refines
#print axioms SectorLisp.C.gc_int32_checked
#print axioms SectorLisp.C.policy_gc_finite
#print axioms SectorLisp.C.alternating_shared_runs
#print axioms SectorLisp.C.mixed_shared_checked
#print axioms SectorLisp.C.mixed_shared_int32
#print axioms SectorLisp.heapInvariant_write
#print axioms SectorLisp.heapOrdered_oldClosed
#print axioms SectorLisp.heapInvariant_represents
#print axioms SectorLisp.C.evaluator_cons_boundary
#print axioms SectorLisp.C.compactHeap_invariant
#print axioms SectorLisp.C.compactHeap_layout
#print axioms SectorLisp.C.compactHeap_represents
#print axioms SectorLisp.C.compactHeap_oldAgree
#print axioms SectorLisp.C.mixed_gc_heapInvariant
#print axioms SectorLisp.C.gc_boundary_invariant
#print axioms SectorLisp.C.policy_gc_restores
#print axioms SectorLisp.C.encodePtr_injective
#print axioms SectorLisp.C.shared_heapInvariant
#print axioms SectorLisp.C.shared_boundary_state
#print axioms SectorLisp.C.shared_can_allocate_again

#print axioms SectorLisp.C.mixed_gc_logical
#print axioms SectorLisp.C.word_gc_heapCollect
#print axioms SectorLisp.Lisp.eqResult_word
#print axioms SectorLisp.Lisp.gc_alias_eq_observation
#print axioms SectorLisp.Lisp.buildTree_valid
#print axioms SectorLisp.Lisp.buildTree_cells
#print axioms SectorLisp.Lisp.assoc_live
#print axioms SectorLisp.Lisp.pairlis_valid
#print axioms SectorLisp.C.logical_gc_summary
#print axioms SectorLisp.C.heapCollect_valid
#print axioms SectorLisp.Lisp.eval_valid
#print axioms SectorLisp.Lisp.evlis_valid
#print axioms SectorLisp.Lisp.evcon_valid
#print axioms SectorLisp.Lisp.apply_valid
#print axioms SectorLisp.Lisp.eval_result_represents
