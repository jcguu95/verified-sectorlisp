import SectorLispWasm.RepairedReadEntry
import SectorLispWasm.EvalNilControl

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Concrete native evaluator closures, sharing the verified reader/tick state.
Additional evaluator/table/global invariants will be supplied for the remaining branches. -/
structure EvalRuntime extends ReadRuntime where
  evalAddress : Nat
  evlisAddress : Nat
  evalBinding : inst.funcs[22]?=some evalAddress
  evalClosure : funcs[evalAddress]?=some (.funcNative inst (.tf [.i32,.i32] [.i32]) [.i32] EvalBody.eval)
  evlisBinding : inst.funcs[17]?=some evlisAddress
  evlisClosure : funcs[evlisAddress]?=some (.funcNative inst (.tf [.i32,.i32] [.i32])
    [.i32,.i32,.i32,.i32] EvalBody.evlis)

/-- A complete native evaluator NIL invocation: tick, original check/hit and caller return.
Only concrete closure/state/resource data is supplied, never a successful body execution. -/
theorem eval_nil_call (env : ReadRuntime) (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (m : Memory) (w : HostWorld) (count fuel finish : Nat) (steps cache pending scratch : I32)
    (environment : Ptr) (index address : Nat) (locals : List ValueType) (rule : I32) (rest : Wasm.Expr)
    (state : ReadRuntimeState env count fuel finish steps cache pending scratch s m)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst)
    (binding : env.inst.funcs[index]?=some address)
    (closure : env.funcs[address]?=some (.funcNative env.inst (.tf [.i32,.i32] [.i32]) locals
      ([.call 6]++EvalBody.nilCheck rule++rest))) :
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 0,const32 (runtimeWord environment),.basic (.call index)],w⟩
      ⟨scanTickStore env.toScanRuntime s fuel steps,caller,[const32 0],hitWorld w rule⟩ ∧
    ReadRuntimeState env count (fuel-1) finish (steps+1) cache pending scratch
      (scanTickStore env.toScanRuntime s fuel steps) m := by
  let f : Frame:={inst:=env.inst,locs:=[.int32 0,.int32 (runtimeWord environment)]++nZeros locals}
  have saved : f.locs[0]?=some (.int32 0) := by simp [f]
  have native:=read_native_tick_entry state positive caller instanceEq index address [.i32,.i32] locals
    [.int32 0,.int32 (runtimeWord environment)] (EvalBody.nilCheck rule++rest) binding closure rfl
  obtain ⟨entryActions,entryRun,_⟩:=browser_run_of_reduceTrans native b w
  have state':=state.afterTick positive
  obtain ⟨suffixActions,suffix⟩:=eval_nil_after_tick b (scanTickStore env.toScanRuntime s fuel steps)
    caller f w rule env.hitAddress (toEList rest) saved env.hitBinding
    (by rw [state'.funcs]; exact env.hitClosure)
  refine ⟨entryActions++suffixActions,?_,state'⟩
  have full:=browser_run_trans entryRun suffix
  simpa only [f,vToEList,toEList,List.map_cons,List.map_nil,List.map_append,List.cons_append,
    List.nil_append,const32] using full

/-- The original Eval NIL source rule is realized by complete native eval22, with exact one-tick
state and no source I/O; host rule bookkeeping is outside the source BIOS event list. -/
theorem eval_nil_correct (env : EvalRuntime) (b : HostBindings) (st : AssemblyReader.ReaderState)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps : I32)
    (scratch : Nat) (environment : Ptr) (effects : AssemblyLisp.PrimitiveEffects)
    (state : ReadRuntimeState env.toReadRuntime st.eval.data.next fuel st.finish steps
      (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 scratch) s m)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst) :
    AssemblyLisp.Eval effects st.eval (.atom 0) environment st.eval (.atom 0) [] ∧
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 0,const32 (runtimeWord environment),.basic (.call 22)],w⟩
      ⟨scanTickStore env.toReadRuntime.toScanRuntime s fuel steps,caller,[const32 0],hitWorld w 0⟩ ∧
    ReadRuntimeState env.toReadRuntime st.eval.data.next (fuel-1) st.finish (steps+1)
      (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 scratch)
      (scanTickStore env.toReadRuntime.toScanRuntime s fuel steps) m := by
  exact ⟨.nil _ _,eval_nil_call env.toReadRuntime b s caller m w st.eval.data.next fuel st.finish steps
    (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 scratch)
    environment 22 env.evalAddress [.i32] 0 EvalBody.evalRest state positive instanceEq
    env.evalBinding env.evalClosure⟩

/-- The original Evlis NIL source rule is realized by complete native evlis17 and its own hit5. -/
theorem evlis_nil_correct (env : EvalRuntime) (b : HostBindings) (st : AssemblyReader.ReaderState)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) (fuel : Nat) (steps : I32)
    (scratch : Nat) (environment : Ptr) (effects : AssemblyLisp.PrimitiveEffects)
    (state : ReadRuntimeState env.toReadRuntime st.eval.data.next fuel st.finish steps
      (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 scratch) s m)
    (positive : 0<fuel) (instanceEq : caller.inst=env.inst) :
    AssemblyLisp.Evlis effects st.eval (.atom 0) environment st.eval (.atom 0) [] ∧
    ∃ actions, BrowserRun b actions
      ⟨s,caller,[const32 0,const32 (runtimeWord environment),.basic (.call 17)],w⟩
      ⟨scanTickStore env.toReadRuntime.toScanRuntime s fuel steps,caller,[const32 0],hitWorld w 5⟩ ∧
    ReadRuntimeState env.toReadRuntime st.eval.data.next (fuel-1) st.finish (steps+1)
      (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 scratch)
      (scanTickStore env.toReadRuntime.toScanRuntime s fuel steps) m := by
  exact ⟨.nil _ _,eval_nil_call env.toReadRuntime b s caller m w st.eval.data.next fuel st.finish steps
    (BitVec.ofNat 32 st.eval.cache.toNat) (extendedByte st.pending) (BitVec.ofNat 32 scratch)
    environment 17 env.evlisAddress [.i32,.i32,.i32,.i32] 5 EvalBody.evlisRest state positive instanceEq
    env.evlisBinding env.evlisClosure⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.eval_nil_call
#print axioms SectorLisp.WasmBridge.RepairedReader.eval_nil_correct
#print axioms SectorLisp.WasmBridge.RepairedReader.evlis_nil_correct
