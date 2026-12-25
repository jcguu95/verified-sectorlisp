import SectorLispWasm.EnsureFailure
import SectorLispWasm.RepairedBrowserWarmup

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- Actual restored initialized store and its one-page memory admit ensure7's
permitted growth-failure execution when more pages are requested. Concrete code,
import and memory bindings are derived from that same store. Successful growth
is also permitted; no determinism or inevitable-failure claim is made. -/
theorem initialized_ensure_growth_failure (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (instanceEq : caller.inst=RepairedInitialization.inst)
    (finish : I32) (nowrap : finish.toNat+65535<4294967296)
    (grow : 1<ceilingPages finish.toNat) (world : HostWorld) :
    ∃ actions out, BrowserRun b actions
      ⟨RepairedReader.BrowserWarmup.restored options,caller,[const32 finish,.basic (.call 7)],world⟩
      ⟨RepairedReader.BrowserWarmup.restored options,caller,out,world⟩ ∧
      ∀ later final, BrowserRun b later
        ⟨RepairedReader.BrowserWarmup.restored options,caller,out,world⟩ final →
        later=[] ∧ final=⟨RepairedReader.BrowserWarmup.restored options,caller,out,world⟩ := by
  have state := RepairedReader.BrowserWarmup.restored_state options
  have funcs := state.funcs
  apply ensure_call_growth_failure_terminal b (RepairedReader.BrowserWarmup.restored options) caller
    RepairedInitialization.inst InitialData.memory finish 1 7 5 4
  · rw [instanceEq];rfl
  · rw [funcs];rfl
  · rfl
  · exact state.memory
  · simpa only [Nat.one_mul,pageSize] using InitialData.memory_length
  · rfl
  · decide
  · exact nowrap
  · exact grow
  · rfl
  · rw [funcs];rfl
  · rfl
  · rw [funcs];rfl

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.initialized_ensure_growth_failure
