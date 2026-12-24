import SectorLispWasm.CopyPointer

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def copyAddressCode : List AdministrativeInstruction := toEList (CopyBody.recurseCode.drop 8 |>.take 6)
def copyLoadCode : List AdministrativeInstruction := toEList (CopyBody.recurseCode.drop 14 |>.take 6)

theorem copy_address_code_exact : copyAddressCode =
    [const32 65536,.basic (.getLocal 3),const32 8,.basic (.binop .i32 (.i .mul)),
      .basic (.binop .i32 (.i .add)),.basic (.setLocal 4)] := by decide +kernel

theorem copy_load_code_exact : copyLoadCode =
    [.basic (.getLocal 4),.basic (.load .i32 none ⟨0,2,0⟩),.basic (.setLocal 5),
      .basic (.getLocal 4),.basic (.load .i32 none ⟨0,2,4⟩),.basic (.setLocal 6)] := by decide +kernel

/-- Original recursive-copy address calculation, including its actual local4 assignment. -/
theorem copy_address_execution (s : StoreRecord) (f : Frame) (index : Nat)
    (lookup : f.locs[3]? = some (.int32 (BitVec.ofNat 32 index))) (locals : 4 < f.locs.length) :
    ReduceTrans (s,f,copyAddressCode)
      (s,setLocalFrame f 4 (.int32 (BitVec.ofNat 32 (cellAddress index))),[]) := by
  let idx := BitVec.ofNat 32 index
  let mul : AdministrativeInstruction := .basic (.binop .i32 (.i .mul))
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let put : AdministrativeInstruction := .basic (.setLocal 4)
  have h1 : ReduceTuple (s,f,copyAddressCode)
      (s,f,[const32 65536,const32 idx,const32 8,mul,add,put]) := by
    rw [copy_address_code_exact]
    simpa only [ReduceTuple,const32,mul,add,put,idx,List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal lookup) [const32 65536] [const32 8,mul,add,put] rfl
  have h2 : ReduceTuple (s,f,[const32 65536,const32 idx,const32 8,mul,add,put])
      (s,f,[const32 65536,const32 (idx*8),add,put]) := by
    simpa only [ReduceTuple,mul,List.cons_append,List.nil_append] using
      reduce_context (mul_step s f idx 8) [const32 65536] [add,put] rfl
  have h3 : ReduceTuple (s,f,[const32 65536,const32 (idx*8),add,put])
      (s,f,[const32 (BitVec.ofNat 32 (cellAddress index)),put]) := by
    simpa only [ReduceTuple,add,idx,alloc_address_word,List.cons_append,List.nil_append] using
      reduce_append (add_step s f 65536 (idx*8)) [put]
  have h4 : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 (cellAddress index)),put])
      (s,setLocalFrame f 4 (.int32 (BitVec.ofNat 32 (cellAddress index))),[]) := Reduce.setLocal rfl locals rfl
  exact .tail (.tail (.tail (.tail .refl h1) h2) h3) h4

/-- Frame after the original car and cdr loads; both input pointers are saved before recursion. -/
def copyFieldsFrame (f : Frame) (p q : Ptr) : Frame :=
  setLocalFrame (setLocalFrame f 5 (.int32 (runtimeWord p))) 6 (.int32 (runtimeWord q))

/-- Actual finite-memory field loads agree with the source heap; no load-result premise. -/
theorem copy_load_execution (s : StoreRecord) (f : Frame) (m : Memory)
    (heap : Heap) (next index : Nat) (p q : Ptr)
    (saved : f.locs[4]? = some (.int32 (BitVec.ofNat 32 (cellAddress index))))
    (locals : 6 < f.locs.length) (binding : f.inst.memory[0]? = some 0)
    (memory : s.mems[0]? = some m) (stored : HeapStored heap next (memoryView m.data))
    (allocated : index < next) (found : heap index = some (p,q))
    (fits : cellAddress index < 4294967296) (capacity : cellAddress index+8 ≤ lengthMem m) :
    ReduceTrans (s,f,copyLoadCode) (s,copyFieldsFrame f p q,[]) := by
  let a := BitVec.ofNat 32 (cellAddress index)
  let f1 := setLocalFrame f 5 (.int32 (runtimeWord p))
  let car : AdministrativeInstruction := .basic (.load .i32 none ⟨0,2,0⟩)
  let cdr : AdministrativeInstruction := .basic (.load .i32 none ⟨0,2,4⟩)
  let rest := [.basic (.getLocal 4),cdr,.basic (.setLocal 6)]
  have address : a.toNat = cellAddress index := Nat.mod_eq_of_lt fits
  obtain ⟨carValue,cdrValue⟩ := heapStored_fetch stored allocated found
  have h1 : ReduceTuple (s,f,copyLoadCode)
      (s,f,[const32 a,car,.basic (.setLocal 5)] ++ rest) := by
    rw [copy_load_code_exact]
    simpa only [ReduceTuple,a,car,cdr,rest,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal saved) ([car,.basic (.setLocal 5)] ++ rest)
  have h2 : ReduceTuple (s,f,[const32 a,car,.basic (.setLocal 5)] ++ rest)
      (s,f,[const32 (runtimeWord p),.basic (.setLocal 5)] ++ rest) := by
    have loadStep : Reduce s f [const32 a,car] s f [const32 (runtimeWord p)] := by
      simpa only [car,address,carValue] using
        load_word_step s f m a binding memory (by rw [address]; omega)
    change Reduce s f ([const32 a,car] ++ (.basic (.setLocal 5) :: rest))
      s f ([const32 (runtimeWord p)] ++ (.basic (.setLocal 5) :: rest))
    exact reduce_append loadStep (.basic (.setLocal 5) :: rest)

  have h3 : ReduceTuple (s,f,[const32 (runtimeWord p),.basic (.setLocal 5)] ++ rest)
      (s,f1,rest) := by
    simpa only [ReduceTuple,f1,List.nil_append,const32] using reduce_append
      (Reduce.setLocal (s := s) (f := f) (i := 5) (f' := f1) (v := .int32 (runtimeWord p)) rfl (by omega) rfl) rest
  have saved1 : f1.locs[4]? = some (.int32 a) := by
    simpa only [f1,setLocalFrame_other _ 5 4 _ (by decide)] using saved
  have h4 : ReduceTuple (s,f1,rest) (s,f1,[const32 a,cdr,.basic (.setLocal 6)]) := by
    simpa only [ReduceTuple,rest,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal saved1) [cdr,.basic (.setLocal 6)]
  have h5 : ReduceTuple (s,f1,[const32 a,cdr,.basic (.setLocal 6)])
      (s,f1,[const32 (runtimeWord q),.basic (.setLocal 6)]) := by
    simpa only [ReduceTuple,cdr,address,cdrValue,List.cons_append,List.nil_append] using
      reduce_append (load_word_step_offset s f1 m a 4 binding memory (by rw [address]; omega))
        [.basic (.setLocal 6)]
  have localCount : 6 < f1.locs.length := by simpa [f1,setLocalFrame] using locals
  have h6 : ReduceTuple (s,f1,[const32 (runtimeWord q),.basic (.setLocal 6)])
      (s,copyFieldsFrame f p q,[]) := Reduce.setLocal rfl localCount rfl
  exact .tail (.tail (.tail (.tail (.tail (.tail .refl h1) h2) h3) h4) h5) h6

/-- Loaded fields are available for the two subsequent actual recursive calls. -/
theorem copy_fields_locals (f : Frame) (p q : Ptr) (locals : 6 < f.locs.length) :
    (copyFieldsFrame f p q).locs[5]? = some (.int32 (runtimeWord p)) ∧
    (copyFieldsFrame f p q).locs[6]? = some (.int32 (runtimeWord q)) := by
  constructor
  · rw [copyFieldsFrame,setLocalFrame_other _ 6 5 _ (by decide)]
    simpa only [setLocalFrame] using List.getElem?_set_self (by omega : 5 < f.locs.length)
  · unfold copyFieldsFrame
    simpa only [setLocalFrame,List.length_set] using
      List.getElem?_set_self (show 6 < (setLocalFrame f 5 (.int32 (runtimeWord p))).locs.length by
        simpa [setLocalFrame] using locals)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.copy_address_code_exact
#print axioms SectorLisp.WasmBridge.copy_load_code_exact
#print axioms SectorLisp.WasmBridge.copy_address_execution
#print axioms SectorLisp.WasmBridge.copy_load_execution
#print axioms SectorLisp.WasmBridge.copy_fields_locals
