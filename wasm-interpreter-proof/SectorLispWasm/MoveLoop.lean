import SectorLispWasm.MoveControl

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Observable result of the actual finite compaction loop. -/
structure MoveResult (snapshot : Heap) (mark base count : Nat)
    (s : StoreRecord) (f : Frame) (m : Memory) (s' : StoreRecord) (f' : Frame) (m' : Memory) : Prop where
  memory : s'.mems[0]? = some m'
  stored : HeapStored (movedHeap snapshot mark base count) (base+count) (memoryView m'.data)
  length : lengthMem m' = lengthMem m
  typeEq : m'.type = m.type
  globals : s'.globals = s.globals
  funcs : s'.funcs = s.funcs
  tables : s'.tables = s.tables
  instanceEq : f'.inst = f.inst
  localsLength : f'.locs.length = f.locs.length
  cursor : f'.locs[5]? = some (.int32 (BitVec.ofNat 32 count))
  locals : ∀ j, j ≠ 5 → j ≠ 6 → j ≠ 7 → f'.locs[j]? = f.locs[j]?

/-- Induction constructs all actual loop iterations and the final two-label exit.
No future-iteration or loop-correctness premise is assumed. -/
theorem move_loop_correct (snapshot : Heap) (mark base count remaining : Nat)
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
      (s',f',[]) ∧ MoveResult snapshot mark base count s f m s' f' m' := by
  induction remaining generalizing s f m i with
  | zero =>
    have same : i = count := by omega
    subst i
    refine ⟨s,f,m,move_loop_finish s f count savedCursor savedCount,?_⟩
    exact ⟨memory,stored,rfl,rfl,rfl,rfl,rfl,rfl,rfl,savedCursor,fun _ _ _ _ => rfl⟩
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
    obtain ⟨s',f',m',tail,result⟩ := ih s1 f1 m1 (i+1) (by omega) post marker1 source1 count1 cursor1
      locals1 binding1 memory1 capacity1
    have repeated := reduceTrans_label_context (move_loop_repeat body) 0
    refine ⟨s',f',m',repeated.trans tail,?_⟩
    refine {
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

/-- Original block/loop opening, complete finite movement and actual block exit. -/
theorem move_block_correct (snapshot : Heap) (mark base count : Nat)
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
      MoveResult snapshot mark base count s f m s' f' m' := by
  obtain ⟨s',f',m',run,result⟩ := move_loop_correct snapshot mark base count count s f m 0 (by omega)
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
  exact ⟨s',f',m',opening.trans run,result⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.move_loop_correct
#print axioms SectorLisp.WasmBridge.move_block_correct
