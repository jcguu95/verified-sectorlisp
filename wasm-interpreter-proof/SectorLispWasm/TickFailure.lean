import SectorLispWasm.AbortCore
import SectorLispWasm.Tick

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- Actual zero-fuel tick aborts with code1/detail0 before either fuel-- or
steps++. The exact original store is retained, including all memory/globals. -/
theorem tick_zero_body_abort (s : StoreRecord) (f : Frame)
    (fuelIndex requireAddress abortAddress : Nat) (fuelGlobal : Global)
    (fuelBinding : f.inst.globs[3]?=some fuelIndex)
    (fuelLookup : s.globals[fuelIndex]?=some fuelGlobal)
    (fuelValue : fuelGlobal.val=.int32 0)
    (requireBinding : f.inst.funcs[5]?=some requireAddress)
    (requireClosure : s.funcs[requireAddress]?=some
      (.funcNative f.inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortBinding : f.inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4))) :
    AbortPath s f (toEList GuardBody.tickBody) 1 0 := by
  let check : List AdministrativeInstruction :=
    [.basic (.getGlobal 3),const32 1,const32 0,.basic (.call 5)]
  let suffix := globalModify 3 .sub 1++globalModify 4 .add 1
  have read : ReduceTuple (s,f,check)
      (s,f,[const32 0,const32 1,const32 0,.basic (.call 5)]) := by
    simpa only [ReduceTuple,check,fuelValue,const32,List.cons_append,List.nil_append] using
      reduce_append (global_read_step s f 3 fuelIndex fuelGlobal fuelBinding fuelLookup)
        [const32 1,const32 0,.basic (.call 5)]
  have before : ReduceTrans (s,f,check++suffix)
      (s,f,[const32 0,const32 1,const32 0,.basic (.call 5)]++suffix) :=
    reduceTrans_append (.tail .refl read) suffix
  obtain ⟨out,hole,path,pending⟩ := (require_zero_abort_path s f f.inst 1 0 requireAddress abortAddress
    requireBinding requireClosure abortBinding abortClosure).append suffix
  have exactBody : toEList GuardBody.tickBody=check++suffix := rfl
  rw [exactBody]
  exact ⟨out,hole,before.trans path,pending⟩

/-- Complete actual tick6 invocation with zero fuel reaches abort4. No body
execution, failure state or successful future run is an input. -/
theorem tick_zero_call_terminal (b : HostBindings) (s : StoreRecord) (caller : Frame)
    (inst : Instance) (tickAddress fuelIndex requireAddress abortAddress : Nat) (fuelGlobal : Global)
    (tickBinding : caller.inst.funcs[6]?=some tickAddress)
    (tickClosure : s.funcs[tickAddress]?=some (.funcNative inst (.tf [] []) [] GuardBody.tickBody))
    (fuelBinding : inst.globs[3]?=some fuelIndex) (fuelLookup : s.globals[fuelIndex]?=some fuelGlobal)
    (fuelValue : fuelGlobal.val=.int32 0)
    (requireBinding : inst.funcs[5]?=some requireAddress)
    (requireClosure : s.funcs[requireAddress]?=some
      (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody))
    (abortBinding : inst.funcs[4]?=some abortAddress)
    (abortClosure : s.funcs[abortAddress]?=some (.funcHost (.tf [.i32,.i32] []) (.hostfuncidx 4)))
    (world : HostWorld) :
    ∃ actions out, BrowserRun b actions ⟨s,caller,[.basic (.call 6)],world⟩ ⟨s,caller,out,world⟩ ∧
      ∀ later final, BrowserRun b later ⟨s,caller,out,world⟩ final →
        later=[] ∧ final=⟨s,caller,out,world⟩ := by
  have body := tick_zero_body_abort s ⟨[],inst⟩ fuelIndex requireAddress abortAddress fuelGlobal
    fuelBinding fuelLookup fuelValue requireBinding requireClosure abortBinding abortClosure
  have path := call_native_abort_path s caller inst 6 tickAddress [] [] [] GuardBody.tickBody []
    1 0 tickBinding tickClosure rfl body
  exact path.browser_terminal b world

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.tick_zero_body_abort
#print axioms SectorLisp.WasmBridge.tick_zero_call_terminal
