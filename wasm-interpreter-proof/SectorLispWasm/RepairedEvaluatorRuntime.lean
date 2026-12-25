import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedEvalMemory
import SectorLispWasm.EvalCallBody

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Exact concrete closures for every remaining mutually recursive evaluator helper.
The direct interpreter has no compiled node entries: its initial-count global is zero.
No future body execution is part of this runtime contract. -/
structure EvaluatorRuntime extends AssocRuntime where
  evconAddress : Nat
  applyAddress : Nat
  applicationAddress : Nat
  dynamicAddress : Nat
  evconBinding : inst.funcs[18]?=some evconAddress
  evconCode : Wasm.Expr := EvalCallBody.evcon
  evconClosure : funcs[evconAddress]?=some (.funcNative inst (.tf [.i32,.i32] [.i32])
    [.i32,.i32,.i32,.i32] evconCode)
  applyBinding : inst.funcs[19]?=some applyAddress
  applyClosure : funcs[applyAddress]?=some (.funcNative inst (.tf [.i32,.i32,.i32] [.i32])
    [.i32,.i32,.i32,.i32,.i32,.i32,.i32] EvalCallBody.apply)
  applicationBinding : inst.funcs[20]?=some applicationAddress
  applicationClosure : funcs[applicationAddress]?=some (.funcNative inst (.tf [.i32,.i32,.i32] [.i32])
    [.i32,.i32,.i32] EvalCallBody.application)
  dynamicBinding : inst.funcs[21]?=some dynamicAddress
  dynamicClosure : funcs[dynamicAddress]?=some (.funcNative inst (.tf [.i32,.i32] [.i32]) [.i32,.i32] EvalCallBody.dynamic)
  initialTemplate : Global
  dynamicTemplate : Global
  initialBinding : inst.globs[0]?=some 0
  dynamicBindingGlobal : inst.globs[11]?=some 11

/-- Reader/heap resources plus both evaluator-specific global values. The initialized
zero initial-count is retained explicitly, so the static table branch can be excluded. -/
structure EvaluatorState (env : EvaluatorRuntime) (count fuel finish : Nat)
    (steps cache pending scratch hits : I32) (s : StoreRecord) (m : Memory) : Prop extends
    ReadRuntimeState env.toReadRuntime count fuel finish steps cache pending scratch s m where
  initialLookup : s.globals[0]?=some {env.initialTemplate with val:=.int32 0}
  dynamicLookup : s.globals[11]?=some {env.dynamicTemplate with val:=.int32 hits}

/-- Tick preserves initial-count and dynamic bookkeeping, in addition to every reader field. -/
theorem EvaluatorState.afterTick {env : EvaluatorRuntime} {count fuel finish : Nat}
    {steps cache pending scratch hits : I32} {s : StoreRecord} {m : Memory}
    (state : EvaluatorState env count fuel finish steps cache pending scratch hits s m) (positive : 0<fuel) :
    EvaluatorState env count (fuel-1) finish (steps+1) cache pending scratch hits
      (scanTickStore env.toScanRuntime s fuel steps) m := by
  refine ⟨state.toReadRuntimeState.afterTick positive,?_,?_⟩
  · rw [assoc_tick_frame env.toReadRuntime s fuel steps 0 (by decide) (by decide)]; exact state.initialLookup
  · rw [assoc_tick_frame env.toReadRuntime s fuel steps 11 (by decide) (by decide)]; exact state.dynamicLookup

/-- Every reader/global field survives the real global11 write. -/
theorem EvaluatorState.afterDynamic {env : EvaluatorRuntime} {count fuel finish : Nat}
    {steps cache pending scratch hits : I32} {s : StoreRecord} {m : Memory}
    (state : EvaluatorState env count fuel finish steps cache pending scratch hits s m) :
    EvaluatorState env count fuel finish steps cache pending scratch (hits+1)
      (writeGlobal s 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1))) m := by
  have other (index : Nat) (different : 11≠index) :
      (writeGlobal s 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1))).globals[index]?=s.globals[index]? :=
    global_write_other _ _ _ _ _ different
  refine ⟨⟨⟨state.funcs,?_,?_,?_,?_,?_,?_,state.countFits,state.fuelFits,state.memory⟩,?_,?_,?_,state.finishBound⟩,?_,?_⟩
  · rw [other 1 (by decide)]; exact state.countLookup
  · rw [other 3 (by decide)]; exact state.fuelLookup
  · rw [other 4 (by decide)]; exact state.stepsLookup
  · rw [other 7 (by decide)]; exact state.cacheLookup
  · rw [other 8 (by decide)]; exact state.pendingLookup
  · rw [other 9 (by decide)]; exact state.scratchLookup
  · rw [other 2 (by decide)]; exact state.frontierLookup
  · rw [other 6 (by decide)]; exact state.atomLookup
  · rw [other 5 (by decide)]; exact state.heapLimitLookup
  · rw [other 0 (by decide)]; exact state.initialLookup
  · exact global_write_lookup s 11 _ _ state.dynamicLookup

/-- Complete actual get_global/add/set_global prefix; it changes only dynamic_hits. -/
theorem evaluator_dynamic_increment {env : EvaluatorRuntime} {count fuel finish : Nat}
    {steps cache pending scratch hits : I32} {s : StoreRecord} {m : Memory}
    (state : EvaluatorState env count fuel finish steps cache pending scratch hits s m)
    (f : Frame) (instanceEq : f.inst=env.inst) :
    ReduceTrans (s,f,toEList (EvalCallBody.dynamic.take 4))
      (writeGlobal s 11 {env.dynamicTemplate with val:=.int32 hits} (.int32 (hits+1)),f,[]) := by
  exact global_modify_execution s f 11 11 {env.dynamicTemplate with val:=.int32 hits} hits 1 (hits+1) .add
    (by rw [instanceEq]; exact env.dynamicBindingGlobal) state.dynamicLookup rfl rfl

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluatorState.afterTick
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluatorState.afterDynamic
#print axioms SectorLisp.WasmBridge.RepairedReader.evaluator_dynamic_increment
