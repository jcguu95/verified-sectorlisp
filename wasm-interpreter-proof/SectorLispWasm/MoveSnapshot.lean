import SectorLispWasm.MoveWord

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Heap view after moving i cells from a fixed physical snapshot to the saved mark.
Unused bytes remain in memory; the final collector's smaller allocation frontier hides them. -/
def movedHeap (snapshot : Heap) (mark base i : Nat) : Heap := fun a =>
  if a < mark then snapshot a else
  if a < mark+i then snapshot (base+(a-mark)) else snapshot a

theorem movedHeap_initial (snapshot : Heap) (mark base : Nat) : movedHeap snapshot mark base 0 = snapshot := by
  funext a
  simp only [movedHeap,Nat.add_zero]
  split <;> simp_all

theorem movedHeap_unread (snapshot : Heap) (mark base i j : Nat) (order : mark ≤ base) (unread : i ≤ j) :
    movedHeap snapshot mark base i (base+j) = snapshot (base+j) := by
  have old : ¬base+j < mark := by omega
  have moved : ¬base+j < mark+i := by omega
  simp [movedHeap,old,moved]

theorem movedHeap_written (snapshot : Heap) (mark base i j : Nat) (written : j < i) :
    movedHeap snapshot mark base i (mark+j) = snapshot (base+j) := by
  have old : ¬mark+j < mark := by omega
  have moved : mark+j < mark+i := by omega
  simp [movedHeap,old,moved]

/-- Moving one cell extends the copied prefix while retaining every unread source cell. -/
theorem movedHeap_write (snapshot : Heap) (mark base i : Nat) (p q : Ptr)
    (found : snapshot (base+i) = some (p,q)) :
    write (movedHeap snapshot mark base i) (mark+i) (p,q) = movedHeap snapshot mark base (i+1) := by
  funext a
  by_cases old : a < mark
  · have ne : a ≠ mark+i := by omega
    simp [write,movedHeap,old,ne]
  · by_cases same : a = mark+i
    · subst a
      simp [write,movedHeap,show ¬mark+i < mark by omega,show mark+i < mark+(i+1) by omega,found]
    · have equivalence : (a < mark+i) = (a < mark+(i+1)) := by apply propext; omega
      simp [write,movedHeap,old,same,equivalence]

/-- An actual in-place cell update preserves the remaining allocated physical heap. -/
theorem heapStored_replace {heap : Heap} {frontier target : Nat} {m : Memory}
    (stored : HeapStored heap frontier (memoryView m.data)) (p q : Ptr)
    (capacity : cellAddress target+8 ≤ lengthMem m) :
    HeapStored (write heap target (p,q)) frontier (memoryView (cellMemory m target p q).data) := by
  intro a allocated
  by_cases same : a = target
  · subst a
    exact ⟨p,q,write_here heap target (p,q),cellMemory_car m target p q capacity,
      cellMemory_cdr m target p q capacity⟩
  · obtain ⟨hp,hq,found,car,cdr⟩ := stored a allocated
    obtain ⟨carSame,cdrSame⟩ := cellMemory_other m target a p q capacity same
    refine ⟨hp,hq,?_,carSame.trans car,cdrSame.trans cdr⟩
    simpa [write,same] using found

/-- Original ordered load/store pairs advance the actual finite-memory snapshot invariant.
Loaded values and source preservation are derived, not assumed. -/
theorem move_snapshot_execution (s : StoreRecord) (f : Frame) (m : Memory)
    (snapshot : Heap) (mark base count i : Nat)
    (stored : HeapStored (movedHeap snapshot mark base i) (base+count) (memoryView m.data))
    (fromLocal : f.locs[6]? = some (.int32 (BitVec.ofNat 32 (cellAddress (base+i)))))
    (toLocal : f.locs[7]? = some (.int32 (BitVec.ofNat 32 (cellAddress (mark+i)))))
    (binding : f.inst.memory[0]? = some 0) (memory : s.mems[0]? = some m)
    (order : mark ≤ base) (cursor : i < count)
    (fits : cellAddress (base+count) < 4294967296)
    (capacity : cellAddress (base+count) ≤ lengthMem m) :
    ReduceTrans (s,f,toEList CollectBody.cellCode)
      (updSMem s (updateListAt s.mems 0 (movedCellMemory m (base+i) (mark+i))),f,[]) ∧
    HeapStored (movedHeap snapshot mark base (i+1)) (base+count)
      (memoryView (movedCellMemory m (base+i) (mark+i)).data) ∧
    lengthMem (movedCellMemory m (base+i) (mark+i)) = lengthMem m := by
  have readBound : cellAddress (base+i)+8 ≤ lengthMem m := by unfold cellAddress at capacity ⊢; omega
  have sourceFits : cellAddress (base+i) < 4294967296 := by unfold cellAddress at fits ⊢; omega
  have targetBound : cellAddress (mark+i)+8 ≤ lengthMem m := by unfold cellAddress at capacity ⊢; omega
  have run := move_cell_execution s f m (base+i) (mark+i) fromLocal toLocal binding memory
    (by omega) sourceFits readBound
  obtain ⟨p,q,found,car,cdr⟩ := stored (base+i) (by omega)
  have original : snapshot (base+i) = some (p,q) := by
    simpa only [movedHeap_unread snapshot mark base i i order (Nat.le_refl _)] using found
  have result : movedCellMemory m (base+i) (mark+i) = cellMemory m (mark+i) p q := by
    simp only [movedCellMemory,cellMemory,car,cdr]
  refine ⟨run,?_,?_⟩
  · rw [result,← movedHeap_write snapshot mark base i p q original]
    exact heapStored_replace stored p q targetBound
  · rw [result]
    exact cellMemory_length m (mark+i) p q targetBound

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.movedHeap_initial
#print axioms SectorLisp.WasmBridge.movedHeap_unread
#print axioms SectorLisp.WasmBridge.movedHeap_written
#print axioms SectorLisp.WasmBridge.movedHeap_write
#print axioms SectorLisp.WasmBridge.heapStored_replace
#print axioms SectorLisp.WasmBridge.move_snapshot_execution
