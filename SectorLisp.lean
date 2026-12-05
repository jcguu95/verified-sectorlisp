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
