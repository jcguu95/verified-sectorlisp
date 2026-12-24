import SectorLispWasm.CopyReturn

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def copySaveCount : List AdministrativeInstruction := toEList (CopyBody.recurseCode.drop 30 |>.take 2)
def copyAllocateCode : List AdministrativeInstruction := toEList (CopyBody.recurseCode.drop 30 |>.take 6)
def copyAllocationSuffix : List AdministrativeInstruction := toEList (CopyBody.recurseCode.drop 30)

theorem copy_allocate_code_exact : copySaveCount = [.basic (.getGlobal 1),.basic (.setLocal 7)] ∧
    copyAllocateCode = copySaveCount ++ [.basic (.getLocal 5),.basic (.getLocal 6),.basic (.call 12),.basic .drop] ∧
    copyAllocationSuffix = copyAllocateCode ++ copyReturnCode := by decide +kernel

/-- Save the actual pre-allocation heap count in original local7. -/
theorem copy_save_count_execution (s : StoreRecord) (f : Frame) (next countIndex : Nat) (g : Global)
    (binding : f.inst.globs[1]? = some countIndex) (found : s.globals[countIndex]? = some g)
    (value : g.val = .int32 (BitVec.ofNat 32 next)) (locals : 7 < f.locs.length) :
    ReduceTrans (s,f,copySaveCount) (s,setLocalFrame f 7 (.int32 (BitVec.ofNat 32 next)),[]) := by
  have h1 : ReduceTuple (s,f,copySaveCount)
      (s,f,[const32 (BitVec.ofNat 32 next),.basic (.setLocal 7)]) := by
    rw [copy_allocate_code_exact.1]
    simpa only [ReduceTuple,value,const32,List.cons_append,List.nil_append] using
      reduce_append (global_read_step s f 1 countIndex g binding found) [.basic (.setLocal 7)]
  have h2 : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 next),.basic (.setLocal 7)])
      (s,setLocalFrame f 7 (.int32 (BitVec.ofNat 32 next)),[]) := Reduce.setLocal rfl locals rfl
  exact .tail (.tail .refl h1) h2

/-- Actual count save, field reads, native alloc and drop; full alloc proof is instantiated directly. -/
theorem copy_allocate_execution (s : StoreRecord) (f : Frame) (m : Memory) (heap : Heap)
    (next address : Nat) (p q : Ptr) (h : AllocContext s f.inst m next)
    (stored : HeapStored heap next (memoryView m.data))
    (savedHead : f.locs[5]? = some (.int32 (runtimeWord p)))
    (savedTail : f.locs[6]? = some (.int32 (runtimeWord q))) (locals : 7 < f.locs.length)
    (binding : f.inst.funcs[12]? = some address)
    (closure : s.funcs[address]? = some
      (.funcNative f.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32] AllocBody.body)) :
    ReduceTrans (s,f,copyAllocateCode)
      (fullAllocStore s m next h p q,setLocalFrame f 7 (.int32 (BitVec.ofNat 32 next)),[]) ∧
    HeapStored (fun a => if a = next then some (p,q) else heap a) (next+1)
      (memoryView (cellMemory (ensuredMemory m (allocEnd next)) next p q).data) := by
  let f1 := setLocalFrame f 7 (.int32 (BitVec.ofNat 32 next))
  let tailCode : List AdministrativeInstruction := [.basic (.getLocal 5),.basic (.getLocal 6),.basic (.call 12),.basic .drop]
  have save := copy_save_count_execution s f next h.countIndex h.countGlobal h.countBinding
    h.countLookup h.countValue locals
  have savedHead1 : f1.locs[5]? = some (.int32 (runtimeWord p)) := by
    simpa only [f1,setLocalFrame_other _ 7 5 _ (by decide)] using savedHead
  have savedTail1 : f1.locs[6]? = some (.int32 (runtimeWord q)) := by
    simpa only [f1,setLocalFrame_other _ 7 6 _ (by decide)] using savedTail
  have readHead : ReduceTuple (s,f1,tailCode)
      (s,f1,[const32 (runtimeWord p),.basic (.getLocal 6),.basic (.call 12),.basic .drop]) := by
    simpa only [ReduceTuple,tailCode,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal savedHead1) [.basic (.getLocal 6),.basic (.call 12),.basic .drop]
  have readTail : ReduceTuple
      (s,f1,[const32 (runtimeWord p),.basic (.getLocal 6),.basic (.call 12),.basic .drop])
      (s,f1,[const32 (runtimeWord p),const32 (runtimeWord q),.basic (.call 12),.basic .drop]) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal savedTail1) [const32 (runtimeWord p)] [.basic (.call 12),.basic .drop] rfl
  obtain ⟨alloc,represented⟩ := alloc_call_execution s f1 f.inst m heap next address p q h binding closure stored
  have allocDrop := reduceTrans_append alloc [.basic .drop]
  have discard : ReduceTuple (fullAllocStore s m next h p q,f1,[const32 (runtimeWord (.cell next)),.basic .drop])
      (fullAllocStore s m next h p q,f1,[]) := .simple .drop
  have reads : ReduceTrans (s,f1,tailCode)
      (s,f1,[const32 (runtimeWord p),const32 (runtimeWord q),.basic (.call 12),.basic .drop]) :=
    .tail (.tail .refl readHead) readTail
  have allocate : ReduceTrans (s,f1,tailCode) (fullAllocStore s m next h p q,f1,[]) := by
    have call : ReduceTrans
        (s,f1,[const32 (runtimeWord p),const32 (runtimeWord q),.basic (.call 12),.basic .drop])
        (fullAllocStore s m next h p q,f1,[const32 (runtimeWord (.cell next)),.basic .drop]) := by
      simpa only [List.cons_append,List.nil_append] using allocDrop
    exact (reads.trans call).tail discard
  have prepare : ReduceTrans (s,f,copySaveCount ++ tailCode) (s,f1,tailCode) := by
    simpa only [List.nil_append] using reduceTrans_append save tailCode
  refine ⟨?_,represented⟩
  rw [copy_allocate_code_exact.2.1]
  exact prepare.trans allocate

/-- Entire post-recursion suffix: actual allocation and exact logical result. -/
theorem copy_allocation_suffix_execution (s : StoreRecord) (f : Frame) (m : Memory) (heap : Heap)
    (mark base next address : Nat) (p q : Ptr) (h : AllocContext s f.inst m next)
    (stored : HeapStored heap next (memoryView m.data))
    (marker : f.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)))
    (limit : f.locs[1]? = some (.int32 (BitVec.ofNat 32 base)))
    (savedHead : f.locs[5]? = some (.int32 (runtimeWord p)))
    (savedTail : f.locs[6]? = some (.int32 (runtimeWord q))) (locals : 7 < f.locs.length)
    (binding : f.inst.funcs[12]? = some address)
    (closure : s.funcs[address]? = some
      (.funcNative f.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32] AllocBody.body))
    (baseFits : base < 4294967296) (order : base ≤ next) :
    ReduceTrans (s,f,copyAllocationSuffix)
      (fullAllocStore s m next h p q,setLocalFrame f 7 (.int32 (BitVec.ofNat 32 next)),
        [const32 (runtimeWord (.cell (mark+(next-base))))]) ∧
    HeapStored (fun a => if a = next then some (p,q) else heap a) (next+1)
      (memoryView (cellMemory (ensuredMemory m (allocEnd next)) next p q).data) := by
  let f1 := setLocalFrame f 7 (.int32 (BitVec.ofNat 32 next))
  obtain ⟨alloc,represented⟩ := copy_allocate_execution s f m heap next address p q h stored
    savedHead savedTail locals binding closure
  have marker1 : f1.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)) := by
    simpa only [f1,setLocalFrame_other _ 7 0 _ (by decide)] using marker
  have limit1 : f1.locs[1]? = some (.int32 (BitVec.ofNat 32 base)) := by
    simpa only [f1,setLocalFrame_other _ 7 1 _ (by decide)] using limit
  have count1 : f1.locs[7]? = some (.int32 (BitVec.ofNat 32 next)) := by
    simpa only [f1,setLocalFrame] using List.getElem?_set_self locals
  have result := copy_return_execution (fullAllocStore s m next h p q) f1 mark base next
    marker1 count1 limit1 baseFits order
  have allocation : ReduceTrans (s,f,copyAllocateCode ++ copyReturnCode)
      (fullAllocStore s m next h p q,f1,copyReturnCode) := by
    simpa only [List.nil_append] using reduceTrans_append alloc copyReturnCode
  refine ⟨?_,represented⟩
  rw [copy_allocate_code_exact.2.2]
  exact allocation.trans result

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.copy_allocate_code_exact
#print axioms SectorLisp.WasmBridge.copy_save_count_execution
#print axioms SectorLisp.WasmBridge.copy_allocate_execution
#print axioms SectorLisp.WasmBridge.copy_allocation_suffix_execution
