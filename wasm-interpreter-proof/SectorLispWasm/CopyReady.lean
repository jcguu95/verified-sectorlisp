import SectorLispWasm.CopyStart

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Actual ready frame retains the mark/base parameters and both loaded source fields. -/
theorem copy_ready_locals (f : Frame) (index : Nat) (p q : Ptr) (mark base : I32)
    (marker : f.locs[0]? = some (.int32 mark)) (limit : f.locs[1]? = some (.int32 base))
    (locals : 6 < f.locs.length) :
    (copyReadyFrame f index p q).locs[0]? = some (.int32 mark) ∧
    (copyReadyFrame f index p q).locs[1]? = some (.int32 base) ∧
    (copyReadyFrame f index p q).locs[5]? = some (.int32 (runtimeWord p)) ∧
    (copyReadyFrame f index p q).locs[6]? = some (.int32 (runtimeWord q)) := by
  let addressFrame := setLocalFrame (setLocalFrame f 3 (.int32 (BitVec.ofNat 32 index)))
    4 (.int32 (BitVec.ofNat 32 (cellAddress index)))
  have localCount : 6 < addressFrame.locs.length := by simpa [addressFrame,setLocalFrame] using locals
  obtain ⟨head,tail⟩ := copy_fields_locals addressFrame p q localCount
  refine ⟨?_,?_,head,tail⟩
  · simpa [copyReadyFrame,copyFieldsFrame,setLocalFrame] using marker
  · simpa [copyReadyFrame,copyFieldsFrame,setLocalFrame] using limit

def copyCarArguments : List AdministrativeInstruction := toEList (CopyBody.recurseCode.drop 20 |>.take 3)

theorem copy_car_arguments_exact : copyCarArguments =
    [.basic (.getLocal 0),.basic (.getLocal 1),.basic (.getLocal 5)] := by decide +kernel

/-- Actual argument reads for the first recursive call, in car-first order. -/
theorem copy_car_arguments_execution (s : StoreRecord) (f : Frame) (index : Nat) (p q : Ptr)
    (mark base : I32) (marker : f.locs[0]? = some (.int32 mark))
    (limit : f.locs[1]? = some (.int32 base)) (locals : 6 < f.locs.length) :
    ReduceTrans (s,copyReadyFrame f index p q,copyCarArguments)
      (s,copyReadyFrame f index p q,[const32 mark,const32 base,const32 (runtimeWord p)]) := by
  let ready := copyReadyFrame f index p q
  obtain ⟨savedMark,savedBase,savedHead,_⟩ := copy_ready_locals f index p q mark base marker limit locals
  have h1 : ReduceTuple (s,ready,copyCarArguments)
      (s,ready,[const32 mark,.basic (.getLocal 1),.basic (.getLocal 5)]) := by
    rw [copy_car_arguments_exact]
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_append (Reduce.getLocal savedMark) [.basic (.getLocal 1),.basic (.getLocal 5)]
  have h2 : ReduceTuple (s,ready,[const32 mark,.basic (.getLocal 1),.basic (.getLocal 5)])
      (s,ready,[const32 mark,const32 base,.basic (.getLocal 5)]) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append] using
      reduce_context (Reduce.getLocal savedBase) [const32 mark] [.basic (.getLocal 5)] rfl
  have h3 : ReduceTuple (s,ready,[const32 mark,const32 base,.basic (.getLocal 5)])
      (s,ready,[const32 mark,const32 base,const32 (runtimeWord p)]) := by
    simpa only [ReduceTuple,const32,List.cons_append,List.nil_append,List.append_nil] using
      reduce_context (Reduce.getLocal savedHead) [const32 mark,const32 base] [] (by simp [constList,isConst,const32])
  exact .tail (.tail (.tail .refl h1) h2) h3

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.copy_ready_locals
#print axioms SectorLisp.WasmBridge.copy_car_arguments_exact
#print axioms SectorLisp.WasmBridge.copy_car_arguments_execution
