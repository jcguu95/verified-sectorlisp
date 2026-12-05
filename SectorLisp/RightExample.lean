import SectorLisp.RightGC
import SectorLisp.RecursiveExample

namespace SectorLisp.C

def sharedRightAbstract : CopyResult :=
  ⟨write (write (write (write (mirrorHeap sharedHeap) 3 (.atom 0, .atom 1))
    4 (.atom 0, .cell 3)) 5 (.atom 0, .atom 1)) 6 (.cell 4, .cell 5), 7, .cell 6⟩

theorem shared_right_abstract_runs :
    copy (mirrorHeap sharedHeap) 0 4 (mirrorHeap sharedHeap) 3 (.cell 2) =
      some sharedRightAbstract := by rfl

def sharedRightMemory : Memory :=
  consWords (consWords (consWords (consWords sharedSourceMemory 3 1 0)
    4 (-2) 0) 5 1 0) 6 (-6) (-4)

theorem shared_right_wordGc_runs : wordGcRight 0 6 4 sharedSourceMemory (-6) (-6) =
    some ⟨sharedRightMemory, -14, -8⟩ := by rfl

theorem shared_right_then_move :
    CRepresents (move 8 sharedRightMemory 0 (-6)).memory (-8) sharedValue := by
  have closed : OldClosed sharedHeap 0 := by intro a p q ha; omega
  obtain ⟨out, execution, result⟩ := right_collector_then_move shared_source_layout
    shared_source_bound closed (by decide) shared_represents shared_right_abstract_runs
  have eq : physicalResult 0 3 out sharedRightAbstract =
      (⟨sharedRightMemory, -14, -8⟩ : GcResult) :=
    Option.some.inj (execution.symm.trans shared_right_wordGc_runs)
  have memory := congrArg GcResult.memory eq
  change out = sharedRightMemory at memory
  change CRepresents (move 8 out 0 (-6)).memory (-8) sharedValue at result
  rw [memory] at result
  exact result

/-- Both physical executions yield the same tree, with different car addresses.
This records layout dependence, not a claim about arbitrary Lisp EQ contexts. -/
theorem shared_order_comparison :
    CRepresents (move 8 sharedCollectedMemory 0 (-6)).memory (-8) sharedValue ∧
    CRepresents (move 8 sharedRightMemory 0 (-6)).memory (-8) sharedValue ∧
    (move 8 sharedCollectedMemory 0 (-6)).memory (-8) = -2 ∧
    (move 8 sharedRightMemory 0 (-6)).memory (-8) = -6 :=
  ⟨shared_recursive_then_move, shared_right_then_move, rfl, rfl⟩

end SectorLisp.C

#print axioms SectorLisp.C.shared_right_wordGc_runs
#print axioms SectorLisp.C.shared_right_then_move
#print axioms SectorLisp.C.shared_order_comparison
