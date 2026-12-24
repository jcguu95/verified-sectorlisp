import SectorLispWasm.MoveLoop
import SectorLispWasm.CopyStaging
import SectorLisp.HeapCompact

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- The moved physical prefix is exactly the original logical compacted heap.
Scratch fields were adjusted by copying; movement does not renumber them again. -/
theorem moved_staging_compact (src h : Heap) (mark base count a : Nat)
    (order : mark ≤ base) (oldAgree : ∀ b, b < mark → src b = h b)
    (live : a < mark+count) :
    movedHeap (stagingHeap src h mark base) mark base count a = C.compactHeap h mark base count a := by
  by_cases old : a < mark
  · have before : a < base := by omega
    simp [movedHeap,stagingHeap,C.compactHeap,old,before,oldAgree a old]
  · have after : ¬base+(a-mark) < base := by omega
    simp only [movedHeap,stagingHeap,C.compactHeap,if_neg old,if_pos live,if_neg after]
    rfl

/-- Retain actual bytes and shrink only the allocation frontier to the logical GC result. -/
theorem heapStored_compact (src h : Heap) (mark base count : Nat) (m : Memory)
    (order : mark ≤ base) (oldAgree : ∀ b, b < mark → src b = h b)
    (stored : HeapStored (movedHeap (stagingHeap src h mark base) mark base count)
      (base+count) (memoryView m.data)) :
    HeapStored (C.compactHeap h mark base count) (mark+count) (memoryView m.data) := by
  intro a live
  obtain ⟨p,q,found,car,cdr⟩ := stored a (by omega)
  rw [moved_staging_compact src h mark base count a order oldAgree live] at found
  exact ⟨p,q,found,car,cdr⟩

/-- Complete original block/loop execution realizes the canonical compactHeap prefix. -/
theorem move_compact_correct (src h : Heap) (mark base count : Nat)
    (s : StoreRecord) (f : Frame) (m : Memory)
    (stored : HeapStored (stagingHeap src h mark base) (base+count) (memoryView m.data))
    (marker : f.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)))
    (source : f.locs[2]? = some (.int32 (BitVec.ofNat 32 base)))
    (savedCount : f.locs[4]? = some (.int32 (BitVec.ofNat 32 count)))
    (savedCursor : f.locs[5]? = some (.int32 0)) (locals : 7 < f.locs.length)
    (binding : f.inst.memory[0]? = some 0) (memory : s.mems[0]? = some m)
    (order : mark ≤ base) (fits : cellAddress (base+count) < 4294967296)
    (capacity : cellAddress (base+count) ≤ lengthMem m)
    (oldAgree : ∀ b, b < mark → src b = h b) :
    ∃ s' f' m', ReduceTrans (s,f,toEList CollectBody.move) (s',f',[]) ∧
      MoveResult (stagingHeap src h mark base) mark base count s f m s' f' m' ∧
      HeapStored (C.compactHeap h mark base count) (mark+count) (memoryView m'.data) := by
  obtain ⟨s',f',m',run,result⟩ := move_block_correct (stagingHeap src h mark base) mark base count
    s f m stored marker source savedCount savedCursor locals binding memory order fits capacity
  exact ⟨s',f',m',run,result,heapStored_compact src h mark base count m' order oldAgree result.stored⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.moved_staging_compact
#print axioms SectorLisp.WasmBridge.heapStored_compact
#print axioms SectorLisp.WasmBridge.move_compact_correct
