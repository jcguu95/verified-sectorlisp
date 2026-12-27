import SectorLispWasm.RepairedEvaluatorZeroAbort
import SectorLispWasm.RepairedRawCollectorInitial
import SectorLispWasm.CollectParts

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Actual collect16 reads and saves the returned heap frontier before copy15's
zero-fuel tick abort. The real collector/copy frames and unexecuted move/count
continuation are retained; no future failure run or copy source is assumed. -/
theorem EvaluatorState.collect_zero_abort {env : EvaluatorRuntime} {count finish : Nat}
    {steps cache pending scratch hits : I32} {s : StoreRecord} {m : Memory}
    (state : EvaluatorState env count 0 finish steps cache pending scratch hits s m)
    (abort : EvaluatorAbortRuntime env) (profile : EvaluatorCopyProfile env)
    (caller : Frame) (instanceEq : caller.inst=env.inst) (address mark : Nat) (pointer : Ptr)
    (binding : env.inst.funcs[16]?=some address)
    (closure : env.funcs[address]?=some (.funcNative env.inst (.tf [.i32,.i32] [.i32])
      [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    AbortPath s caller [const32 (BitVec.ofNat 32 mark),const32 (runtimeWord pointer),.basic (.call 16)] 1 0 := by
  let locals : List ValueType := [.i32,.i32,.i32,.i32,.i32,.i32]
  let args : List Wasm.Value := [.int32 (BitVec.ofNat 32 mark),.int32 (runtimeWord pointer)]
  let f:=collectCallFrame env.inst (BitVec.ofNat 32 mark) (runtimeWord pointer)
  let f1:=collectBaseFrame f count
  let suffix:=toEList (collectAfterCopy++CollectBody.move++CollectBody.suffix)
  have copyBinding : env.inst.funcs[15]?=some profile.runtime.copyAddress := by
    rw [←profile.instanceEq];exact profile.runtime.copyBinding
  have copyClosure : env.funcs[profile.runtime.copyAddress]?=some
      (.funcNative env.inst (.tf [.i32,.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32] CopyBody.body) := by
    rw [←profile.funcsEq,←profile.instanceEq];exact profile.runtime.copyClosure
  have copyAbort : AbortPath s f1
      [const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 count),const32 (runtimeWord pointer),.basic (.call 15)] 1 0 := by
    simpa only [vToEList,List.map_cons,List.map_nil,const32,List.cons_append,List.nil_append] using
      state.ticked_zero_abort abort f1 (by simp [f1,f,collectBaseFrame,collectCallFrame,setLocalFrame])
        15 profile.runtime.copyAddress [.i32,.i32,.i32] [.i32] [.i32,.i32,.i32,.i32,.i32]
        (CopyBody.atomCheck++CopyBody.indexCode++CopyBody.oldCheck++CopyBody.recurseCode)
        [.int32 (BitVec.ofNat 32 mark),.int32 (BitVec.ofNat 32 count),.int32 (runtimeWord pointer)] rfl
        copyBinding (by simpa only [CopyBody.body,List.append_assoc] using copyClosure)
  have save:=collect_save_base s f count
    {env.countTemplate with val:=.int32 (BitVec.ofNat 32 count)}
    (by change env.inst.globs[1]?=some 1;exact env.countBinding) state.countLookup rfl
    (by simp [f,collectCallFrame,nZeros])
  have read:=collect_arguments s f1 mark count pointer
    (by simp [f1,f,collectBaseFrame,collectCallFrame,setLocalFrame,nZeros])
    (by simp [f1,f,collectBaseFrame,collectCallFrame,setLocalFrame,nZeros])
    (by simp [f1,f,collectBaseFrame,collectCallFrame,setLocalFrame,nZeros])
  have shape : CollectBody.body=[.getGlobal 1,.setLocal 2]++collectArgs++[.call 15]++
      (collectAfterCopy++CollectBody.move++CollectBody.suffix) := by rfl
  have collectorPrefix : ReduceTrans (s,f,toEList CollectBody.body)
      (s,f1,[const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 count),const32 (runtimeWord pointer),.basic (.call 15)]++suffix) := by
    have saved:=reduceTrans_append save (toEList collectArgs++[.basic (.call 15)]++suffix)
    have ready:=reduceTrans_append read ([.basic (.call 15)]++suffix)
    have composed:=saved.trans ready
    simpa only [ReduceTrans,shape,toEList,List.map_append,List.map_cons,List.map_nil,List.nil_append,List.append_assoc,
      List.cons_append,f1,suffix] using composed
  have call : ReduceTuple (s,caller,vToEList args++[.basic (.call 16)])
      (s,caller,vToEList args++[.invoke address]) := by
    simpa only [ReduceTuple,List.append_nil] using
      reduce_context (Reduce.call (by rw [instanceEq];exact binding)) (vToEList args) [] (v_to_e_is_const_list args)
  have invoke : ReduceTuple (s,caller,vToEList args++[.invoke address])
      (s,caller,[.local 1 f [.label 1 [] (toEList CollectBody.body)]]) := by
    exact Reduce.invokeNative (.funcNative env.inst (.tf [.i32,.i32] [.i32]) locals CollectBody.body)
      [.i32,.i32] locals args 2 6 (nZeros locals) env.inst
      (by rw [state.funcs];exact closure) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have entered : ReduceTrans
      (s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord pointer),.basic (.call 16)])
      (s,caller,[.local 1 f [.label 1 [] (toEList CollectBody.body)]]) := by
    simpa only [ReduceTrans,args,vToEList,List.map_cons,List.map_nil,const32,List.cons_append,List.nil_append] using
      (FromMathlib.Relation.ReflTransGen.tail (FromMathlib.Relation.ReflTransGen.tail .refl call) invoke)
  obtain ⟨out,hole,path,pending⟩:=(copyAbort.append suffix).native caller 1
  exact ⟨out,hole,entered.trans ((reduceTrans_native_context collectorPrefix caller 1).trans path),pending⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluatorState.collect_zero_abort
