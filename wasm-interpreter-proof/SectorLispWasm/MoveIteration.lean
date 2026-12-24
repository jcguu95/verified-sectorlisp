import SectorLispWasm.MoveCursor

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def moveNextFrame (f : Frame) (mark base i : Nat) : Frame :=
  setLocalFrame (moveAddressFrame f mark base i) 5 (.int32 (BitVec.ofNat 32 (i+1)))

/-- Every original loop-body instruction executes, retaining the actual back branch.
This advances the finite-memory snapshot invariant; label/repetition closure is separate. -/
theorem move_iteration_execution (s : StoreRecord) (f : Frame) (m : Memory)
    (snapshot : Heap) (mark base count i : Nat)
    (stored : HeapStored (movedHeap snapshot mark base i) (base+count) (memoryView m.data))
    (marker : f.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)))
    (source : f.locs[2]? = some (.int32 (BitVec.ofNat 32 base)))
    (savedCount : f.locs[4]? = some (.int32 (BitVec.ofNat 32 count)))
    (savedCursor : f.locs[5]? = some (.int32 (BitVec.ofNat 32 i))) (locals : 7 < f.locs.length)
    (binding : f.inst.memory[0]? = some 0) (memory : s.mems[0]? = some m)
    (order : mark ≤ base) (cursor : i < count)
    (fits : cellAddress (base+count) < 4294967296)
    (capacity : cellAddress (base+count) ≤ lengthMem m) :
    ReduceTrans (s,f,toEList CollectBody.moveBody)
      (updSMem s (updateListAt s.mems 0 (movedCellMemory m (base+i) (mark+i))),
        moveNextFrame f mark base i,[.basic (.br 0)]) ∧
    HeapStored (movedHeap snapshot mark base (i+1)) (base+count)
      (memoryView (movedCellMemory m (base+i) (mark+i)).data) ∧
    lengthMem (movedCellMemory m (base+i) (mark+i)) = lengthMem m := by
  have countFits : count < 4294967296 := by unfold cellAddress at fits; omega
  have iFits : i < 4294967296 := by omega
  have test := move_test_continue s f i count savedCursor savedCount iFits countFits cursor
  let f1 := moveAddressFrame f mark base i
  let m1 := movedCellMemory m (base+i) (mark+i)
  let s1 := updSMem s (updateListAt s.mems 0 m1)
  have addresses := move_addresses_execution s f mark base i marker source savedCursor locals
  obtain ⟨fromLocal,toLocal⟩ := move_address_locals f mark base i locals
  obtain ⟨cells,post,length⟩ := move_snapshot_execution s f1 m snapshot mark base count i stored
    fromLocal toLocal binding memory order cursor fits capacity
  have cursor1 : f1.locs[5]? = some (.int32 (BitVec.ofNat 32 i)) := by
    simpa only [f1,moveAddressFrame,setLocalFrame_other _ 7 5 _ (by decide),
      setLocalFrame_other _ 6 5 _ (by decide)] using savedCursor
  have locals1 : 5 < f1.locs.length := by simp only [f1,moveAddressFrame,setLocalFrame,List.length_set]; omega
  have advance := move_advance_execution s1 f1 i cursor1 locals1
  have testRest : ReduceTrans (s,f,toEList CollectBody.moveBody)
      (s,f,toEList (CollectBody.fromCode ++ CollectBody.toCode) ++
        toEList CollectBody.cellCode ++ toEList CollectBody.advance) := by
    simpa only [CollectBody.moveBody,toEList,List.map_append,List.append_assoc,List.nil_append] using
      reduceTrans_append test (toEList (CollectBody.fromCode ++ CollectBody.toCode) ++
        toEList CollectBody.cellCode ++ toEList CollectBody.advance)
  have addressRest : ReduceTrans
      (s,f,toEList (CollectBody.fromCode ++ CollectBody.toCode) ++ toEList CollectBody.cellCode ++ toEList CollectBody.advance)
      (s,f1,toEList CollectBody.cellCode ++ toEList CollectBody.advance) := by
    simpa only [List.append_assoc,List.nil_append] using
      reduceTrans_append addresses (toEList CollectBody.cellCode ++ toEList CollectBody.advance)
  have cellRest : ReduceTrans (s,f1,toEList CollectBody.cellCode ++ toEList CollectBody.advance)
      (s1,f1,toEList CollectBody.advance) := by
    simpa only [List.nil_append] using reduceTrans_append cells (toEList CollectBody.advance)
  exact ⟨((testRest.trans addressRest).trans cellRest).trans advance,post,length⟩

/-- An iteration updates only cursor/from/to locals and preserves the caller's remaining locals. -/
theorem move_next_frame (f : Frame) (mark base i : Nat) (locals : 7 < f.locs.length) :
    (moveNextFrame f mark base i).inst = f.inst ∧
    (moveNextFrame f mark base i).locs.length = f.locs.length ∧
    (moveNextFrame f mark base i).locs[5]? = some (.int32 (BitVec.ofNat 32 (i+1))) ∧
    (∀ j, j ≠ 5 → j ≠ 6 → j ≠ 7 → (moveNextFrame f mark base i).locs[j]? = f.locs[j]?) := by
  refine ⟨rfl,?_,?_,?_⟩
  · simp [moveNextFrame,moveAddressFrame,setLocalFrame]
  · unfold moveNextFrame
    simpa only [setLocalFrame] using List.getElem?_set_self
      (show 5 < (moveAddressFrame f mark base i).locs.length by
        simp only [moveAddressFrame,setLocalFrame,List.length_set]; omega)
  · intro j cursor source target
    simp only [moveNextFrame,moveAddressFrame,setLocalFrame_other _ 5 j _ (Ne.symm cursor),
      setLocalFrame_other _ 7 j _ (Ne.symm target),setLocalFrame_other _ 6 j _ (Ne.symm source)]

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.move_iteration_execution
#print axioms SectorLisp.WasmBridge.move_next_frame
