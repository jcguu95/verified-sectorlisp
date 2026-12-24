import SectorLispWasm.MoveCompact
import SectorLispWasm.ScanPreserves

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- BOTH actual word stores in one compaction iteration preserve the full name
and atomic-byte region. The target is a heap-cell address at/above65536. -/
theorem moved_cell_low_bytes (m : Memory) (source target : Nat)
    (capacity : cellAddress target+8≤lengthMem m) :
    ScanPreserves m (movedCellMemory m source target) 65536 := by
  intro address low
  unfold movedCellMemory
  rw [wordMemory_view _ _ _ (by rw [wordMemory_length _ _ _ (by omega)]; omega),
    store32_outside _ (Or.inl (by unfold cellAddress; omega)),
    wordMemory_view _ _ _ (by omega),store32_outside _ (Or.inl (by unfold cellAddress; omega))]

theorem move_loop_byte_frame (snapshot : Heap) (mark base count remaining : Nat)
    (s : StoreRecord) (f : Frame) (m : Memory) (i : Nat) (finish : i+remaining = count)
    (stored : HeapStored (movedHeap snapshot mark base i) (base+count) (memoryView m.data))
    (marker : f.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)))
    (source : f.locs[2]? = some (.int32 (BitVec.ofNat 32 base)))
    (savedCount : f.locs[4]? = some (.int32 (BitVec.ofNat 32 count)))
    (savedCursor : f.locs[5]? = some (.int32 (BitVec.ofNat 32 i))) (locals : 7 < f.locs.length)
    (binding : f.inst.memory[0]? = some 0) (memory : s.mems[0]? = some m)
    (order : mark ≤ base) (fits : cellAddress (base+count) < 4294967296)
    (capacity : cellAddress (base+count) ≤ lengthMem m) :
    ∃ s' f' m', ReduceTrans (s,f,[.label 0 [] [moveLoopLabel (toEList CollectBody.moveBody)]])
      (s',f',[]) ∧ MoveResult snapshot mark base count s f m s' f' m' ∧ ScanPreserves m m' 65536 := by
  induction remaining generalizing s f m i with
  | zero =>
    have same : i = count := by omega
    subst i
    refine ⟨s,f,m,move_loop_finish s f count savedCursor savedCount,?_⟩
    exact ⟨⟨memory,stored,rfl,rfl,rfl,rfl,rfl,rfl,rfl,savedCursor,fun _ _ _ _ => rfl⟩,ScanPreserves.refl m 65536⟩
  | succ remaining ih =>
    have before : i < count := by omega
    obtain ⟨body,post,length⟩ := move_iteration_execution s f m snapshot mark base count i
      stored marker source savedCount savedCursor locals binding memory order before fits capacity
    let s1 := updSMem s (updateListAt s.mems 0 (movedCellMemory m (base+i) (mark+i)))
    let f1 := moveNextFrame f mark base i
    let m1 := movedCellMemory m (base+i) (mark+i)
    obtain ⟨instance1,length1,cursor1,frame1⟩ := move_next_frame f mark base i locals
    have marker1 : f1.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)) :=
      (frame1 0 (by decide) (by decide) (by decide)).trans marker
    have source1 : f1.locs[2]? = some (.int32 (BitVec.ofNat 32 base)) :=
      (frame1 2 (by decide) (by decide) (by decide)).trans source
    have count1 : f1.locs[4]? = some (.int32 (BitVec.ofNat 32 count)) :=
      (frame1 4 (by decide) (by decide) (by decide)).trans savedCount
    have locals1 : 7 < f1.locs.length := by rw [show f1.locs.length = f.locs.length from length1]; exact locals
    have binding1 : f1.inst.memory[0]? = some 0 := by rw [show f1.inst = f.inst from instance1]; exact binding
    have memory1 : s1.mems[0]? = some m1 := by simp [s1,m1,updSMem,updateListAt]
    have capacity1 : cellAddress (base+count) ≤ lengthMem m1 := by rw [show lengthMem m1 = lengthMem m from length]; exact capacity
    obtain ⟨s',f',m',tail,result,byteFrame⟩ := ih s1 f1 m1 (i+1) (by omega) post marker1 source1 count1 cursor1
      locals1 binding1 memory1 capacity1
    have repeated := reduceTrans_label_context (move_loop_repeat body) 0
    refine ⟨s',f',m',repeated.trans tail,?_,?_⟩
    · refine {
        memory := result.memory
        stored := result.stored
        length := result.length.trans length
        typeEq := result.typeEq
        globals := result.globals
        funcs := result.funcs
        tables := result.tables
        instanceEq := result.instanceEq.trans instance1
        localsLength := result.localsLength.trans length1
        cursor := result.cursor
        locals := ?_ }
      intro j cursor source target
      exact (result.locals j cursor source target).trans (frame1 j cursor source target)
    · have capacity1 : cellAddress (mark+i)+8≤lengthMem m := by
        unfold cellAddress at capacity ⊢; omega
      exact (moved_cell_low_bytes m (base+i) (mark+i) capacity1).trans byteFrame

/-- Original block/loop opening, complete finite movement and actual block exit. -/
theorem move_block_byte_frame (snapshot : Heap) (mark base count : Nat)
    (s : StoreRecord) (f : Frame) (m : Memory)
    (stored : HeapStored snapshot (base+count) (memoryView m.data))
    (marker : f.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)))
    (source : f.locs[2]? = some (.int32 (BitVec.ofNat 32 base)))
    (savedCount : f.locs[4]? = some (.int32 (BitVec.ofNat 32 count)))
    (savedCursor : f.locs[5]? = some (.int32 0)) (locals : 7 < f.locs.length)
    (binding : f.inst.memory[0]? = some 0) (memory : s.mems[0]? = some m)
    (order : mark ≤ base) (fits : cellAddress (base+count) < 4294967296)
    (capacity : cellAddress (base+count) ≤ lengthMem m) :
    ∃ s' f' m', ReduceTrans (s,f,toEList CollectBody.move) (s',f',[]) ∧
      MoveResult snapshot mark base count s f m s' f' m' ∧ ScanPreserves m m' 65536 := by
  obtain ⟨s',f',m',run,result,byteFrame⟩ := move_loop_byte_frame snapshot mark base count count s f m 0 (by omega)
    (by rw [movedHeap_initial]; exact stored) marker source savedCount savedCursor locals binding memory order fits capacity
  have block : ReduceTuple (s,f,toEList CollectBody.move) (s,f,[.label 0 [] [moveLoopInstruction]]) :=
    Reduce.block (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have loop : ReduceTuple (s,f,[moveLoopInstruction]) (s,f,[moveLoopLabel (toEList CollectBody.moveBody)]) :=
    Reduce.loop (tn := []) (tm := []) (vs := []) rfl rfl rfl
  have enterLoop := reduce_label_context loop 0
  have opening : ReduceTrans (s,f,toEList CollectBody.move)
      (s,f,[.label 0 [] [moveLoopLabel (toEList CollectBody.moveBody)]]) :=
    FromMathlib.Relation.ReflTransGen.tail
      (FromMathlib.Relation.ReflTransGen.tail FromMathlib.Relation.ReflTransGen.refl block) enterLoop
  exact ⟨s',f',m',opening.trans run,result,byteFrame⟩


/-- The complete compacted heap execution retains low bytes, not merely logical cells. -/
theorem move_compact_byte_frame (src h : Heap) (mark base count : Nat)
    (s : StoreRecord) (f : Frame) (m : Memory)
    (stored : HeapStored (stagingHeap src h mark base) (base+count) (memoryView m.data))
    (marker : f.locs[0]?=some (.int32 (BitVec.ofNat 32 mark)))
    (source : f.locs[2]?=some (.int32 (BitVec.ofNat 32 base)))
    (savedCount : f.locs[4]?=some (.int32 (BitVec.ofNat 32 count)))
    (savedCursor : f.locs[5]?=some (.int32 0)) (locals : 7<f.locs.length)
    (binding : f.inst.memory[0]?=some 0) (memory : s.mems[0]?=some m)
    (order : mark≤base) (fits : cellAddress (base+count)<4294967296)
    (capacity : cellAddress (base+count)≤lengthMem m) (oldAgree : ∀ a, a<mark → src a=h a) :
    ∃ s' f' m', ReduceTrans (s,f,toEList CollectBody.move) (s',f',[]) ∧
      MoveResult (stagingHeap src h mark base) mark base count s f m s' f' m' ∧
      HeapStored (C.compactHeap h mark base count) (mark+count) (memoryView m'.data) ∧
      ScanPreserves m m' 65536 := by
  obtain ⟨s',f',m',run,result,byteFrame⟩:=move_block_byte_frame (stagingHeap src h mark base) mark base count
    s f m stored marker source savedCount savedCursor locals binding memory order fits capacity
  exact ⟨s',f',m',run,result,heapStored_compact src h mark base count m' order oldAgree result.stored,byteFrame⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.moved_cell_low_bytes
#print axioms SectorLisp.WasmBridge.move_loop_byte_frame
#print axioms SectorLisp.WasmBridge.move_block_byte_frame
#print axioms SectorLisp.WasmBridge.move_compact_byte_frame
