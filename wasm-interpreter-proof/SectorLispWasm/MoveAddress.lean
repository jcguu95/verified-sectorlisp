import SectorLispWasm.MoveSnapshot
import SectorLispWasm.Arithmetic
import SectorLispWasm.AllocArithmetic

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

def moveAddressCode (baseLocal addressLocal : Nat) : List AdministrativeInstruction :=
  [const32 65536,.basic (.getLocal baseLocal),.basic (.getLocal 5),.basic (.binop .i32 (.i .add)),
    const32 8,.basic (.binop .i32 (.i .mul)),.basic (.binop .i32 (.i .add)),.basic (.setLocal addressLocal)]

/-- Original pointer-base/cursor address calculation, with every actual local and arithmetic step. -/
theorem move_address_execution (s : StoreRecord) (f : Frame) (base i baseLocal addressLocal : Nat)
    (savedBase : f.locs[baseLocal]? = some (.int32 (BitVec.ofNat 32 base)))
    (savedCursor : f.locs[5]? = some (.int32 (BitVec.ofNat 32 i)))
    (locals : addressLocal < f.locs.length) :
    ReduceTrans (s,f,moveAddressCode baseLocal addressLocal)
      (s,setLocalFrame f addressLocal (.int32 (BitVec.ofNat 32 (cellAddress (base+i)))),[]) := by
  let bw := BitVec.ofNat 32 base
  let iw := BitVec.ofNat 32 i
  let add : AdministrativeInstruction := .basic (.binop .i32 (.i .add))
  let mul : AdministrativeInstruction := .basic (.binop .i32 (.i .mul))
  let put : AdministrativeInstruction := .basic (.setLocal addressLocal)
  have sum : bw+iw = BitVec.ofNat 32 (base+i) := (BitVec.ofNat_add base i).symm
  have address : (65536 : I32)+(bw+iw)*8 = BitVec.ofNat 32 (cellAddress (base+i)) := by
    rw [sum,alloc_address_word]
  have h1 : ReduceTuple (s,f,moveAddressCode baseLocal addressLocal)
      (s,f,[const32 65536,const32 bw,.basic (.getLocal 5),add,const32 8,mul,add,put]) := by
    simpa only [ReduceTuple,const32,moveAddressCode,bw,add,mul,put,List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal savedBase) [const32 65536]
        [.basic (.getLocal 5),add,const32 8,mul,add,put] rfl
  have h2 : ReduceTuple (s,f,[const32 65536,const32 bw,.basic (.getLocal 5),add,const32 8,mul,add,put])
      (s,f,[const32 65536,const32 bw,const32 iw,add,const32 8,mul,add,put]) := by
    simpa only [ReduceTuple,const32,iw,add,mul,put,List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal savedCursor) [const32 65536,const32 bw]
        [add,const32 8,mul,add,put] rfl
  have h3 : ReduceTuple (s,f,[const32 65536,const32 bw,const32 iw,add,const32 8,mul,add,put])
      (s,f,[const32 65536,const32 (bw+iw),const32 8,mul,add,put]) := by
    simpa only [ReduceTuple,const32,add,mul,put,List.cons_append,List.nil_append] using
      reduce_context (add_step s f bw iw) [const32 65536] [const32 8,mul,add,put] rfl
  have h4 : ReduceTuple (s,f,[const32 65536,const32 (bw+iw),const32 8,mul,add,put])
      (s,f,[const32 65536,const32 ((bw+iw)*8),add,put]) := by
    simpa only [ReduceTuple,const32,add,mul,put,List.cons_append,List.nil_append] using
      reduce_context (mul_step s f (bw+iw) 8) [const32 65536] [add,put] rfl
  have h5 : ReduceTuple (s,f,[const32 65536,const32 ((bw+iw)*8),add,put])
      (s,f,[const32 (BitVec.ofNat 32 (cellAddress (base+i))),put]) := by
    simpa only [ReduceTuple,const32,add,put,address,List.cons_append,List.nil_append] using
      reduce_append (add_step s f 65536 ((bw+iw)*8)) [put]
  have h6 : ReduceTuple (s,f,[const32 (BitVec.ofNat 32 (cellAddress (base+i))),put])
      (s,setLocalFrame f addressLocal (.int32 (BitVec.ofNat 32 (cellAddress (base+i)))),[]) :=
    Reduce.setLocal rfl locals rfl
  exact .tail (.tail (.tail (.tail (.tail (.tail .refl h1) h2) h3) h4) h5) h6

def moveAddressFrame (f : Frame) (mark base i : Nat) : Frame :=
  setLocalFrame (setLocalFrame f 6 (.int32 (BitVec.ofNat 32 (cellAddress (base+i)))))
    7 (.int32 (BitVec.ofNat 32 (cellAddress (mark+i))))

/-- Both original address computations preserve the machine store and update only locals6/7. -/
theorem move_addresses_execution (s : StoreRecord) (f : Frame) (mark base i : Nat)
    (savedMark : f.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)))
    (savedBase : f.locs[2]? = some (.int32 (BitVec.ofNat 32 base)))
    (savedCursor : f.locs[5]? = some (.int32 (BitVec.ofNat 32 i))) (locals : 7 < f.locs.length) :
    ReduceTrans (s,f,toEList (CollectBody.fromCode ++ CollectBody.toCode))
      (s,moveAddressFrame f mark base i,[]) := by
  let f1 := setLocalFrame f 6 (.int32 (BitVec.ofNat 32 (cellAddress (base+i))))
  have first := move_address_execution s f base i 2 6 savedBase savedCursor (by omega)
  have marker1 : f1.locs[0]? = some (.int32 (BitVec.ofNat 32 mark)) := by
    simpa only [f1,setLocalFrame_other _ 6 0 _ (by decide)] using savedMark
  have cursor1 : f1.locs[5]? = some (.int32 (BitVec.ofNat 32 i)) := by
    simpa only [f1,setLocalFrame_other _ 6 5 _ (by decide)] using savedCursor
  have locals1 : 7 < f1.locs.length := by simpa [f1,setLocalFrame] using locals
  have second := move_address_execution s f1 mark i 0 7 marker1 cursor1 locals1
  have firstRest : ReduceTrans (s,f,moveAddressCode 2 6 ++ moveAddressCode 0 7)
      (s,f1,moveAddressCode 0 7) := by
    simpa only [List.nil_append] using reduceTrans_append first (moveAddressCode 0 7)
  exact firstRest.trans second

/-- The computed locals contain the exact finite-memory source/destination addresses. -/
theorem move_address_locals (f : Frame) (mark base i : Nat) (locals : 7 < f.locs.length) :
    (moveAddressFrame f mark base i).locs[6]? = some (.int32 (BitVec.ofNat 32 (cellAddress (base+i)))) ∧
    (moveAddressFrame f mark base i).locs[7]? = some (.int32 (BitVec.ofNat 32 (cellAddress (mark+i)))) := by
  refine ⟨?_,?_⟩
  · unfold moveAddressFrame
    rw [setLocalFrame_other _ 7 6 _ (by decide)]
    simpa only [setLocalFrame] using List.getElem?_set_self (by omega : 6 < f.locs.length)
  · unfold moveAddressFrame
    simpa only [setLocalFrame] using List.getElem?_set_self
      (show 7 < (setLocalFrame f 6 (.int32 (BitVec.ofNat 32 (cellAddress (base+i))))).locs.length by
        simpa [setLocalFrame] using locals)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.move_address_execution
#print axioms SectorLisp.WasmBridge.move_addresses_execution
#print axioms SectorLisp.WasmBridge.move_address_locals
