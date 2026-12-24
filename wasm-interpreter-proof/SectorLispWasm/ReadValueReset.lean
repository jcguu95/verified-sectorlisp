import SectorLispWasm.ReadValueEntry
import SectorLispWasm.EvaluatorRuntime

namespace SectorLisp.WasmBridge
open Wasm

/-- The actual pending8 assignment, retaining its original global metadata. -/
def readResetStore (env : ReadRuntime) (s : StoreRecord) (pending raw : I32) : StoreRecord :=
  writeGlobal s 8 {env.pendingTemplate with val:=.int32 pending} (.int32 raw)

/-- The real assignment establishes the new pending without constraining the old byte. -/
theorem ReadRuntimeState.afterPendingReset {env : ReadRuntime} {count fuel finish : Nat}
    {steps cache pending scratch raw : I32} {s : StoreRecord} {m : Memory}
    (state : ReadRuntimeState env count fuel finish steps cache pending scratch s m) :
    ReadRuntimeState env count fuel finish steps cache raw scratch (readResetStore env s pending raw) m := by
  have other (index : Nat) (different : 8≠index) :
      (readResetStore env s pending raw).globals[index]?=s.globals[index]? :=
    global_write_other _ _ _ _ _ different
  refine ⟨⟨state.funcs,?_,?_,?_,?_,?_,?_,state.countFits,state.fuelFits,state.memory⟩,?_,?_,?_,state.finishBound⟩
  · rw [other 1 (by decide)]; exact state.countLookup
  · rw [other 3 (by decide)]; exact state.fuelLookup
  · rw [other 4 (by decide)]; exact state.stepsLookup
  · rw [other 7 (by decide)]; exact state.cacheLookup
  · exact global_write_lookup s 8 _ _ state.pendingLookup
  · rw [other 9 (by decide)]; exact state.scratchLookup
  · rw [other 2 (by decide)]; exact state.frontierLookup
  · rw [other 6 (by decide)]; exact state.atomLookup
  · rw [other 5 (by decide)]; exact state.heapLimitLookup

/-- Initial-count0 and dynamic-hits11 also survive the actual pending reset. -/
theorem EvaluatorState.afterPendingReset {env : EvaluatorRuntime} {count fuel finish : Nat}
    {steps cache pending scratch hits raw : I32} {s : StoreRecord} {m : Memory}
    (state : EvaluatorState env count fuel finish steps cache pending scratch hits s m) :
    EvaluatorState env count fuel finish steps cache raw scratch hits
      (readResetStore env.toReadRuntime s pending raw) m := by
  refine ⟨state.toReadRuntimeState.afterPendingReset,?_,?_⟩
  · unfold readResetStore; rw [global_write_other _ 8 0 _ _ (by decide)]; exact state.initialLookup
  · unfold readResetStore; rw [global_write_other _ 8 11 _ _ (by decide)]; exact state.dynamicLookup

/-- Native31 executes the raw cache mask and pending assignment for ANY old pending.
This is the actual prefix once, ending at its real scanner/object body; no extra call/reset. -/
theorem read_value_reset_entry (env : ReadRuntime) (st : AssemblyReader.ReaderState)
    (s : StoreRecord) (caller : Frame) (m : Memory) (fuel : Nat) (steps : I32) (scratch : Nat)
    (state : ReadRuntimeState env st.eval.data.next fuel st.finish steps
      (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 scratch) s m)
    (instanceEq : caller.inst=env.inst) :
    ReduceTrans (s,caller,[.basic (.call 31)])
      (readResetStore env s (extendedByte st.pending) (extendedByte (BitVec.ofNat 8 st.eval.cache.toNat)),caller,[.local 1 (readValueFrame env) [.label 1 [] (toEList [.const (.int32 0),.call 26,.call 29])]]) := by
  let f:=readValueFrame env
  have call : ReduceTuple (s,caller,[.basic (.call 31)]) (s,caller,[.invoke env.valueAddress]) :=
    Reduce.call (by rw [instanceEq]; exact env.valueBinding)
  have invoke : ReduceTuple (s,caller,[.invoke env.valueAddress])
      (s,caller,[.local 1 f [.label 1 [] (toEList ReadBody.valueBody)]]) := by
    exact Reduce.invokeNative (.funcNative env.inst (.tf [] [.i32]) [] ReadBody.valueBody)
      [] [] [] 0 0 [] env.inst (by rw [state.funcs]; exact env.valueClosure)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  let gCache : Global:={env.cacheTemplate with val:=.int32 (BitVec.ofNat 32 st.eval.cache.toNat)}
  let gPending : Global:={env.pendingTemplate with val:=.int32 (extendedByte st.pending)}
  have read : ReduceTuple (s,f,toEList ReadBody.valueEntry)
      (s,f,[const32 (BitVec.ofNat 32 st.eval.cache.toNat),const32 255,
        .basic (.binop .i32 (.i .and)),.basic (.setGlobal 8)]) := by
    simpa only [ReduceTuple,ReadBody.valueEntry,toEList,List.map_cons,List.map_nil,List.cons_append,List.nil_append,const32,gCache] using
      reduce_append (global_read_step s f 7 7 gCache (by change env.inst.globs[7]?=some 7; rw [env.cacheBinding]; exact congrArg some env.cacheIndex)
        state.cacheLookup) [const32 255,.basic (.binop .i32 (.i .and)),.basic (.setGlobal 8)]
  have arithmetic : appBinop (.i .and) (.int32 (BitVec.ofNat 32 st.eval.cache.toNat)) (.int32 255)=
      some (.int32 (extendedByte (BitVec.ofNat 8 st.eval.cache.toNat))) := by
    change some (Wasm.Value.int32 (BitVec.ofNat 32 st.eval.cache.toNat &&& (255:I32)))=some (Wasm.Value.int32 (extendedByte (BitVec.ofNat 8 st.eval.cache.toNat)))
    rw [reader_cache_low_byte]
  have mask : ReduceTuple
      (s,f,[const32 (BitVec.ofNat 32 st.eval.cache.toNat),const32 255,
        .basic (.binop .i32 (.i .and)),.basic (.setGlobal 8)])
      (s,f,[const32 (extendedByte (BitVec.ofNat 8 st.eval.cache.toNat)),.basic (.setGlobal 8)]) :=
    reduce_append (.simple (ReduceSimple.binopSuccess rfl rfl rfl arithmetic)) [.basic (.setGlobal 8)]
  let s' := readResetStore env s (extendedByte st.pending) (extendedByte (BitVec.ofNat 8 st.eval.cache.toNat))
  have put : ReduceTuple (s,f,[const32 (extendedByte (BitVec.ofNat 8 st.eval.cache.toNat)),.basic (.setGlobal 8)]) (s',f,[]) := by
    exact global_write_step s f 8 8 gPending (.int32 (extendedByte (BitVec.ofNat 8 st.eval.cache.toNat))) env.pendingBinding state.pendingLookup
  have reset : ReduceTrans (s,f,toEList ReadBody.valueEntry) (s',f,[]) := .tail (.tail (.tail .refl read) mask) put
  have body : ReduceTrans (s,f,toEList ReadBody.valueBody)
      (s',f,toEList [.const (.int32 0),.call 26,.call 29]) := by
    simpa only [ReadBody.valueBody,toEList,List.map_append,List.nil_append] using
      reduceTrans_append reset (toEList [.const (.int32 0),.call 26,.call 29])
  have entered : ReduceTrans (s,caller,[.basic (.call 31)])
      (s,caller,[.local 1 f [.label 1 [] (toEList ReadBody.valueBody)]]) := .tail (.tail .refl call) invoke
  exact entered.trans (reduceTrans_native_context body caller 1)

end SectorLisp.WasmBridge

#print axioms SectorLisp.WasmBridge.ReadRuntimeState.afterPendingReset

#print axioms SectorLisp.WasmBridge.EvaluatorState.afterPendingReset

#print axioms SectorLisp.WasmBridge.read_value_reset_entry
