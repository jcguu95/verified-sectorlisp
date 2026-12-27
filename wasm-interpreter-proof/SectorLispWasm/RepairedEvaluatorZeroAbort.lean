import SectorLispWasm.RepairedRawEvaluationSimulation
import SectorLispWasm.AbortCore
import SectorLispWasm.TickFailure

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The existing successful runtime does not carry abort4. Supply its exact
original import binding and closure, independently of any future state/run. -/
structure EvaluatorAbortRuntime (env : EvaluatorRuntime) where
  address : Nat
  binding : env.inst.funcs[4]?=some address
  closure : env.funcs[address]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4))

/-- Returned zero-fuel runtime constructs an actual ticked native abort.
All closures and fuel globals are derived from that same returned store. -/
theorem EvaluatorState.ticked_zero_abort {env : EvaluatorRuntime} {count finish : Nat}
    {steps cache pending scratch hits : I32} {s : StoreRecord} {m : Memory}
    (state : EvaluatorState env count 0 finish steps cache pending scratch hits s m)
    (abort : EvaluatorAbortRuntime env) (caller : Frame) (instanceEq : caller.inst=env.inst)
    (index address : Nat) (params results locals : List ValueType) (rest : Wasm.Expr)
    (args : List Wasm.Value) (arguments : args.length=params.length)
    (binding : env.inst.funcs[index]?=some address)
    (closure : env.funcs[address]?=some (.funcNative env.inst (.tf params results) locals ([.call 6]++rest))) :
    AbortPath s caller (vToEList args++[.basic (.call index)]) 1 0 := by
  let tickFrame : Frame:=⟨[],env.inst⟩
  have body:=tick_zero_body_abort s tickFrame 3 env.requireAddress abort.address
    {env.fuelTemplate with val:=.int32 0} env.fuelBinding state.fuelLookup rfl
    env.requireBinding (by rw [state.funcs];exact env.requireClosure)
    abort.binding (by rw [state.funcs];exact abort.closure)
  have tick:=call_native_abort_path s ⟨args++nZeros locals,env.inst⟩ env.inst 6 env.tickAddress
    [] [] [] GuardBody.tickBody [] 1 0 env.tickBinding
    (by rw [state.funcs];exact env.tickClosure) rfl body
  have actualBody : AbortPath s ⟨args++nZeros locals,env.inst⟩ (toEList ([.call 6]++rest)) 1 0 := by
    simpa only [vToEList,toEList,List.map_nil,List.nil_append,List.map_append,List.map_cons]
      using tick.append (toEList rest)
  exact call_native_abort_path s caller env.inst index address params results locals ([.call 6]++rest)
    args 1 0 (by rw [instanceEq];exact binding) (by rw [state.funcs];exact closure) arguments actualBody

/-- Native17 fails at its entry tick, with arbitrary saved raw arguments.
No source tail derivation or failed-execution oracle is supplied. -/
theorem EvaluatorState.evlis_zero_abort {env : EvaluatorRuntime} {count finish : Nat}
    {steps cache pending scratch hits : I32} {s : StoreRecord} {m : Memory}
    (state : EvaluatorState env count 0 finish steps cache pending scratch hits s m)
    (abort : EvaluatorAbortRuntime env) (caller : Frame) (instanceEq : caller.inst=env.inst)
    (arguments environment : I32) :
    AbortPath s caller [const32 arguments,const32 environment,.basic (.call 17)] 1 0 := by
  simpa only [vToEList,List.map_cons,List.map_nil,const32,List.cons_append,List.nil_append] using
    state.ticked_zero_abort abort caller instanceEq 17 env.evlisAddress [.i32,.i32] [.i32]
      [.i32,.i32,.i32,.i32] (EvalBody.nilCheck 5++EvalBody.evlisRest)
      [.int32 arguments,.int32 environment] rfl env.evlisBinding env.evlisClosure

/-- Native22 likewise fails before dispatch or rule hits in the same store. -/
theorem EvaluatorState.eval_zero_abort {env : EvaluatorRuntime} {count finish : Nat}
    {steps cache pending scratch hits : I32} {s : StoreRecord} {m : Memory}
    (state : EvaluatorState env count 0 finish steps cache pending scratch hits s m)
    (abort : EvaluatorAbortRuntime env) (caller : Frame) (instanceEq : caller.inst=env.inst)
    (expression environment : I32) :
    AbortPath s caller [const32 expression,const32 environment,.basic (.call 22)] 1 0 := by
  simpa only [vToEList,List.map_cons,List.map_nil,const32,List.cons_append,List.nil_append] using
    state.ticked_zero_abort abort caller instanceEq 22 env.evalAddress [.i32,.i32] [.i32] [.i32]
      (EvalBody.nilCheck 0++EvalBody.evalRest) [.int32 expression,.int32 environment]
      rfl env.evalBinding env.evalClosure

/-- Scope audit: the existing successful contract reserves the entire remaining
input queue in addition to its source tick cost. Exact exhaustion through this
contract therefore requires an empty initial queue; it cannot certify general
READ-input prefixes at exact fuel. This is a limitation, not a new restriction. -/
theorem RawRecordEvaluationInputs.exact_budget_empty {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {events : List X86.BiosEvent} {cost : Nat} {ceiling : EvaluationCeiling}
    {names : SourceNames} {steps pending hits : I32} {s : StoreRecord} {caller : Frame}
    {m : Memory} {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordEvaluationInputs env bounds st events cost ceiling names cost steps pending hits s caller m w dynamic) :
    st.world.keys=[] := by
  have bound:=inputs.enough
  have length : st.world.keys.length=0 := by omega
  cases h:st.world.keys with
  | nil => rfl
  | cons key rest => simp [h] at length

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluatorState.ticked_zero_abort
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluatorState.evlis_zero_abort
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluatorState.eval_zero_abort
#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationInputs.exact_budget_empty
