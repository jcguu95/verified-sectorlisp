import SectorLisp.GcBounds
import SectorLisp.RecursiveExample

namespace SectorLisp.C

def mixedLeaf1 : GcResult := ⟨consWords sharedSourceMemory 3 1 0, -8, -2⟩
def mixedLeaf2 : GcResult := ⟨consWords mixedLeaf1.memory 4 1 0, -10, -4⟩
def mixedTail : GcResult := ⟨consWords mixedLeaf2.memory 5 (-4) 0, -12, -6⟩

def mixedLeaf1Events : List Access :=
  [.read (-1) 0, .read (-2) 1, .write (-7) 0, .write (-8) 1]
def mixedLeaf2Events : List Access :=
  [.read (-2) 1, .read (-1) 0, .write (-9) 0, .write (-10) 1]
def mixedTailEvents : List Access :=
  [.read (-3) 0, .read (-4) (-2), .read (-2) 1, .read (-1) 0,
   .write (-9) 0, .write (-10) 1, .write (-11) 0, .write (-12) (-4)]

def mixedEvents : List Access :=
  [.read (-6) (-2), .read (-1) 0, .read (-2) 1,
   .write (-7) 0, .write (-8) 1,
   .read (-5) (-4), .read (-3) 0, .read (-4) (-2),
   .read (-2) 1, .read (-1) 0, .write (-9) 0, .write (-10) 1,
   .write (-11) 0, .write (-12) (-4), .write (-13) (-6), .write (-14) (-2)]

/-- The root and second leaf are car-first; the first leaf and tail are
cdr-first. All sixteen events read/write the live memory of this execution. -/
theorem mixed_shared_run :
    GcRun 0 6 sharedSourceMemory (-6) (-6)
      ⟨sharedCollectedMemory, -14, -8⟩ mixedEvents 4 := by
  apply GcRun.carFirst (mark := 0) (k := 6) (m := sharedSourceMemory) (cx := -6) (x := -6)
    (rp := mixedLeaf1) (rq := mixedTail) (ep := mixedLeaf1Events) (eq := mixedTailEvents)
    (dp := 2) (dq := 3) (by decide)
  · apply GcRun.cdrFirst (rp := ⟨sharedSourceMemory, -6, 1⟩)
      (rq := ⟨sharedSourceMemory, -6, 0⟩) (ep := []) (eq := []) (dp := 1) (dq := 1) (by decide)
    · exact .done _ _ _ (by decide)
    · exact .done _ _ _ (by decide)
  · apply GcRun.cdrFirst (rp := mixedLeaf2) (rq := ⟨mixedLeaf1.memory, -8, 0⟩)
      (ep := mixedLeaf2Events) (eq := []) (dp := 2) (dq := 1) (by decide)
    · exact .done _ _ _ (by decide)
    · apply GcRun.carFirst (rp := ⟨mixedLeaf1.memory, -8, 1⟩)
        (rq := ⟨mixedLeaf1.memory, -8, 0⟩) (ep := []) (eq := []) (dp := 1) (dq := 1) (by decide)
      · exact .done _ _ _ (by decide)
      · exact .done _ _ _ (by decide)

theorem shared_source_fresh : FreshFrom sharedHeap 3 := by
  intro a ha
  have h0 : a ≠ 0 := by omega
  have h1 : a ≠ 1 := by omega
  have h2 : a ≠ 2 := by omega
  simp [sharedHeap, h0, h1, h2]

theorem mixed_shared_then_move :
    CRepresents (move 8 sharedCollectedMemory 0 (-6)).memory (-8) sharedValue := by
  have closed : OldClosed sharedHeap 0 := by intro a p q ha; omega
  obtain ⟨next, cx, lower, upper, depth, tree⟩ := mixed_gc_then_move shared_source_layout
    closed (by decide) shared_source_fresh shared_represents mixed_shared_run
  have n : next = 7 := by
    change -14 = frontier next at cx
    unfold frontier at cx
    omega
  subst next
  exact tree

theorem mixed_shared_ram :
    ∀ event, event ∈ mixedEvents → -16384 ≤ event.address ∧ event.address < 16384 := by
  have closed : OldClosed sharedHeap 0 := by intro a p q ha; omega
  exact (gc_run_ram_bounds shared_source_layout closed (by decide) shared_source_fresh
    shared_represents (by decide) mixed_shared_run).2.2

end SectorLisp.C

#print axioms SectorLisp.C.mixed_shared_run
#print axioms SectorLisp.C.mixed_shared_then_move
#print axioms SectorLisp.C.mixed_shared_ram
