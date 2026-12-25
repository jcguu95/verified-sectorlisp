import SectorLisp.X86.OriginalInterpreterEvalCorrect
import SectorLisp.X86.OriginalInterpreterEntryWitness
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
import SectorLisp.WordMemory
import SectorLisp.WordProcedures
import SectorLisp.WordBasic
import SectorLisp.WordRefinement
import SectorLisp.WordExample
import SectorLisp.AtomBounds
import SectorLisp.EvalAtoms
import SectorLisp.HeapTreeBounds
import SectorLisp.GcHeapBudget
import SectorLisp.WordAtoms
import SectorLisp.AllocationMeter
import SectorLisp.MeteredWord
import SectorLisp.WordMeterBounds
import SectorLisp.MeterCoverage
import SectorLisp.MeterExample
import SectorLisp.GcActualBounds
import SectorLisp.MoveEvents
import SectorLisp.WordAccessBounds
import SectorLisp.GcMoveChecks
import SectorLisp.MeterBudgets
import SectorLisp.AccessHelpers
import SectorLisp.AccessRun
import SectorLisp.AccessChecks
import SectorLisp.AccessAllocChecks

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

#print axioms SectorLisp.Word.fields_decode
#print axioms SectorLisp.Word.alloc_matches
#print axioms SectorLisp.Word.tree_encode
#print axioms SectorLisp.Word.tree_decode
#print axioms SectorLisp.Word.collect_refines
#print axioms SectorLisp.Word.eq_result
#print axioms SectorLisp.Word.atom_result
#print axioms SectorLisp.Word.buildTree_refines
#print axioms SectorLisp.Word.assoc_refines
#print axioms SectorLisp.Word.pairlis_refines
#print axioms SectorLisp.Word.eval_refines
#print axioms SectorLisp.Word.evlis_refines
#print axioms SectorLisp.Word.evcon_refines
#print axioms SectorLisp.Word.apply_refines
#print axioms SectorLisp.Word.eval_correspondence
#print axioms SectorLisp.Word.example_eval_runs
#print axioms SectorLisp.Word.example_lisp_correspondence
#print axioms SectorLisp.Word.example_exact_result

#print axioms SectorLisp.heapAtoms_tree
#print axioms SectorLisp.logical_gc_atoms
#print axioms SectorLisp.heapCollect_atoms
#print axioms SectorLisp.Lisp.buildTree_atoms
#print axioms SectorLisp.Lisp.assoc_atoms
#print axioms SectorLisp.Lisp.pairlis_atoms
#print axioms SectorLisp.Lisp.eval_atoms
#print axioms SectorLisp.Lisp.evlis_atoms
#print axioms SectorLisp.Lisp.evcon_atoms
#print axioms SectorLisp.Lisp.apply_atoms
#print axioms SectorLisp.heap_tree_bounds
#print axioms SectorLisp.live_tree_resource_bound
#print axioms SectorLisp.Word.policy_collect_from_heap_budget
#print axioms SectorLisp.Word.bounded_result
#print axioms SectorLisp.Word.eval_bounded
#print axioms SectorLisp.Word.evlis_bounded
#print axioms SectorLisp.Word.evcon_bounded
#print axioms SectorLisp.Word.apply_bounded

#print axioms SectorLisp.Word.Metered.within_seq
#print axioms SectorLisp.Word.Metered.within_collect
#print axioms SectorLisp.Word.Metered.within_ram
#print axioms SectorLisp.Word.Metered.buildTree_erases
#print axioms SectorLisp.Word.Metered.assoc_erases
#print axioms SectorLisp.Word.Metered.pairlis_erases
#print axioms SectorLisp.Word.Metered.collect_erases
#print axioms SectorLisp.Word.Metered.run_erases
#print axioms SectorLisp.Word.Metered.run_restores
#print axioms SectorLisp.Word.Metered.buildTree_within
#print axioms SectorLisp.Word.Metered.pairlis_within
#print axioms SectorLisp.Word.Metered.collect_within
#print axioms SectorLisp.Word.Metered.run_within
#print axioms SectorLisp.Word.Metered.run_frontiers_ram
#print axioms SectorLisp.Word.Metered.buildTree_covered
#print axioms SectorLisp.Word.Metered.assoc_covered
#print axioms SectorLisp.Word.Metered.pairlis_covered
#print axioms SectorLisp.Word.Metered.collect_covered
#print axioms SectorLisp.Word.Metered.eval_covered
#print axioms SectorLisp.Word.Metered.evlis_covered
#print axioms SectorLisp.Word.Metered.evcon_covered
#print axioms SectorLisp.Word.Metered.apply_covered
#print axioms SectorLisp.Word.Metered.executes_covered

#print axioms SectorLisp.Word.Metered.example_metered
#print axioms SectorLisp.Word.Metered.example_charge
#print axioms SectorLisp.Word.Metered.example_recorded_frontiers
#print axioms SectorLisp.Word.Metered.example_erased_eval

#print axioms SectorLisp.C.input32_actual
#print axioms SectorLisp.C.gc_run_input_capacity
#print axioms SectorLisp.C.checked_gc_actual
#print axioms SectorLisp.C.gc_int32_actual
#print axioms SectorLisp.C.gc_ram_actual
#print axioms SectorLisp.C.moveRun_output
#print axioms SectorLisp.C.moveRun_exists
#print axioms SectorLisp.C.sourceValues32_step
#print axioms SectorLisp.C.moveRun_ram
#print axioms SectorLisp.C.moveRun_events32
#print axioms SectorLisp.C.moveRun_loop
#print axioms SectorLisp.Word.live_ptr_int32
#print axioms SectorLisp.Word.fields_checked
#print axioms SectorLisp.Word.cons_checked
#print axioms SectorLisp.C.allowed_ptr_int32
#print axioms SectorLisp.C.staged_values32
#print axioms SectorLisp.C.gc_scratch_values32
#print axioms SectorLisp.Word.Metered.collect_events_checked
#print axioms SectorLisp.Word.Metered.budget_current
#print axioms SectorLisp.Word.Metered.prefix_frontier_bound
#print axioms SectorLisp.Word.Metered.budget_seq_right
#print axioms SectorLisp.Word.Metered.run_counters_int32
#print axioms SectorLisp.C.move_controls32

#print axioms SectorLisp.Word.Traced.buildTree_erases
#print axioms SectorLisp.Word.Traced.assoc_erases
#print axioms SectorLisp.Word.Traced.pairlis_erases
#print axioms SectorLisp.Word.Traced.readTree_erases
#print axioms SectorLisp.Word.Traced.collect_erases
#print axioms SectorLisp.Word.Traced.buildTree_covered
#print axioms SectorLisp.Word.Traced.assoc_covered
#print axioms SectorLisp.Word.Traced.pairlis_covered
#print axioms SectorLisp.Word.Traced.readTree_covered
#print axioms SectorLisp.Word.Traced.collect_covered

#print axioms SectorLisp.Word.Traced.run_erases
#print axioms SectorLisp.Word.Traced.run_covered
#print axioms SectorLisp.Word.Traced.executes_covered

#print axioms SectorLisp.Word.Traced.safe_append
#print axioms SectorLisp.Word.Traced.fields_safe
#print axioms SectorLisp.Word.Traced.assoc_safe
#print axioms SectorLisp.Word.Traced.readTree_safe
#print axioms SectorLisp.Word.Traced.collect_safe

#print axioms SectorLisp.Word.Traced.cons_safe
#print axioms SectorLisp.Word.Traced.buildTree_restores
#print axioms SectorLisp.Word.Traced.pairlis_restores
#print axioms SectorLisp.Word.Traced.buildTree_safe
#print axioms SectorLisp.Word.Traced.pairlis_safe
