import SectorLispWasm.TickFailure
import SectorLispWasm.RepairedBrowserWarmup

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- Any actual native entry whose first instruction is tick6 rejects zero fuel
before running the remaining body. The entire store, caller and host world
are retained. The body shape and concrete closures are explicit, not a future
execution or a source-certificate premise. -/
theorem ticked_native_zero_fuel (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (inst : Instance) (index address tickAddress fuelIndex requireAddress abortAddress : Nat)
    (params results locals : List ValueType) (rest : Wasm.Expr) (args : List Wasm.Value)
    (fuelGlobal : Global) (binding : caller.inst.funcs[index]?=some address)
    (closure : s.funcs[address]?=some (.funcNative inst (.tf params results) locals ([.call 6]++rest)))
    (arguments : args.length=params.length)
    (tickBinding : inst.funcs[6]?=some tickAddress)
    (tickClosure : s.funcs[tickAddress]?=some (.funcNative inst (.tf [] []) [] GuardBody.tickBody))
    (fuelBinding : inst.globs[3]?=some fuelIndex) (fuelLookup : s.globals[fuelIndex]?=some fuelGlobal)
    (fuelValue : fuelGlobal.val=.int32 0)
    (requireBinding : inst.funcs[5]?=some requireAddress)
    (requireClosure : s.funcs[requireAddress]?=some
      (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortBinding : inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
    (world : HostWorld) :
    ∃ actions out, BrowserRun b actions ⟨s,caller,vToEList args++[.basic (.call index)],world⟩
      ⟨s,caller,out,world⟩ ∧ ∀ later final, BrowserRun b later ⟨s,caller,out,world⟩ final →
        later=[] ∧ final=⟨s,caller,out,world⟩ := by
  let entry : Frame := ⟨args++nZeros locals,inst⟩
  have tickBody := tick_zero_body_abort s ⟨[],inst⟩ fuelIndex requireAddress abortAddress fuelGlobal
    fuelBinding fuelLookup fuelValue requireBinding requireClosure abortBinding abortClosure
  have tickCall := call_native_abort_path s entry inst 6 tickAddress [] [] [] GuardBody.tickBody []
    1 0 tickBinding tickClosure rfl tickBody
  have body : AbortPath s entry (toEList ([.call 6]++rest)) 1 0 := by
    simpa only [vToEList,toEList,List.map_nil,List.nil_append,List.map_append,List.map_cons]
      using tickCall.append (toEList rest)
  exact (call_native_abort_path s caller inst index address params results locals ([.call 6]++rest)
    args 1 0 binding closure arguments body).browser_terminal b world

/-- Full actual Eval22 rejects zero fuel for arbitrary raw expression and
environment words, before NIL/symbol/application dispatch or rule hits. -/
theorem eval_zero_fuel_terminal (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (inst : Instance) (expression environment : I32)
    (evalAddress tickAddress fuelIndex requireAddress abortAddress : Nat) (fuelGlobal : Global)
    (evalBinding : caller.inst.funcs[22]?=some evalAddress)
    (evalClosure : s.funcs[evalAddress]?=some (.funcNative inst (.tf [.i32,.i32] [.i32]) [.i32] EvalBody.eval))
    (tickBinding : inst.funcs[6]?=some tickAddress)
    (tickClosure : s.funcs[tickAddress]?=some (.funcNative inst (.tf [] []) [] GuardBody.tickBody))
    (fuelBinding : inst.globs[3]?=some fuelIndex) (fuelLookup : s.globals[fuelIndex]?=some fuelGlobal)
    (fuelValue : fuelGlobal.val=.int32 0)
    (requireBinding : inst.funcs[5]?=some requireAddress)
    (requireClosure : s.funcs[requireAddress]?=some
      (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortBinding : inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
    (world : HostWorld) :
    ∃ actions out, BrowserRun b actions
      ⟨s,caller,[const32 expression,const32 environment,.basic (.call 22)],world⟩ ⟨s,caller,out,world⟩ ∧
      ∀ later final, BrowserRun b later ⟨s,caller,out,world⟩ final →
        later=[] ∧ final=⟨s,caller,out,world⟩ := by
  simpa only [vToEList,List.map_cons,List.map_nil,const32,List.cons_append,List.nil_append] using
    ticked_native_zero_fuel b s caller inst 22 evalAddress tickAddress fuelIndex requireAddress abortAddress
      [.i32,.i32] [.i32] [.i32] (EvalBody.nilCheck 0++EvalBody.evalRest)
      [.int32 expression,.int32 environment] fuelGlobal evalBinding evalClosure rfl tickBinding tickClosure
      fuelBinding fuelLookup fuelValue requireBinding requireClosure abortBinding abortClosure world

/-- Current shipped initialized store after actual browser warm-up/fuel restore
rejects Eval22 at fuel0. All code, import, global and memory-state bindings are
derived from that same store; no generic runtime binding is an input. -/
theorem initialized_eval_zero_fuel (options : RepairedReader.BrowserWarmup.Options)
    (zero : options.fuel=0) (b : HostBindings) (caller : Frame)
    (instanceEq : caller.inst=RepairedInitialization.inst) (expression environment : I32)
    (world : HostWorld) :
    ∃ actions out, BrowserRun b actions
      ⟨RepairedReader.BrowserWarmup.restored options,caller,
        [const32 expression,const32 environment,.basic (.call 22)],world⟩
      ⟨RepairedReader.BrowserWarmup.restored options,caller,out,world⟩ ∧
      ∀ later final, BrowserRun b later
        ⟨RepairedReader.BrowserWarmup.restored options,caller,out,world⟩ final →
        later=[] ∧ final=⟨RepairedReader.BrowserWarmup.restored options,caller,out,world⟩ := by
  have state := RepairedReader.BrowserWarmup.restored_state options
  have funcs := state.funcs
  have fuel : (RepairedReader.BrowserWarmup.restored options).globals[3]?=some ⟨.mut,.int32 0⟩ := by
    have found := state.fuelLookup
    change (RepairedReader.BrowserWarmup.restored options).globals[3]?=some
      ⟨.mut,.int32 (BitVec.ofNat 32 options.fuel)⟩ at found
    have bits : BitVec.ofNat 32 0=(0 : I32) := by decide +kernel
    simpa only [zero,bits] using found
  apply eval_zero_fuel_terminal b (RepairedReader.BrowserWarmup.restored options) caller
    RepairedInitialization.inst expression environment 22 6 3 5 4 ⟨.mut,.int32 0⟩
  · rw [instanceEq];rfl
  · rw [funcs];rfl
  · rfl
  · rw [funcs];rfl
  · rfl
  · exact fuel
  · rfl
  · rfl
  · rw [funcs];rfl
  · rfl
  · rw [funcs];rfl

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ticked_native_zero_fuel
#print axioms SectorLisp.WasmBridge.eval_zero_fuel_terminal
#print axioms SectorLisp.WasmBridge.initialized_eval_zero_fuel
