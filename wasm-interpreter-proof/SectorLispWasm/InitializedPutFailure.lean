import SectorLispWasm.PrintMutationFailure
import SectorLispWasm.RepairedBrowserWarmup

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

private def restoredPut (options : RepairedReader.BrowserWarmup.Options) : PutRuntime := {
  toOutputRuntime := (RepairedReader.BrowserWarmup.runtime options).toOutputRuntime
  putAddress := 32
  putBinding := by rfl
  putClosure := by rfl
}

/-- Actual initialized put32 output-limit execution, deriving all native and
import bindings from the restored shipped module. Accumulated output is an
explicit initial host state; no earlier source run or later return is assumed. -/
theorem initialized_put_output_limit_failure (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (instanceEq : caller.inst=RepairedInitialization.inst)
    (w : HostWorld) (registers byte : I32) (full : 262144≤w.output.length) :
    BrowserFailedExecution b
      ⟨RepairedReader.BrowserWarmup.restored options,caller,[const32 registers,const32 byte,.basic (.call 32)],w⟩
      ⟨RepairedReader.BrowserWarmup.restored options,
        {hitWorld w (if byte=13 then 38 else 39) with output := w.output++[byte]},.outputLimit⟩ := by
  exact put_output_limit_failure (restoredPut options) b (RepairedReader.BrowserWarmup.restored options)
    caller w registers byte instanceEq (RepairedReader.BrowserWarmup.restored_state options).funcs full

/-- Actual initialized put32 event-limit execution retains byte/event/hit and
suspends LF/register/caller continuations. This case excludes configured
mutations; later live-heap mutation cases are separate concrete theorems. -/
theorem initialized_put_event_limit_failure (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (instanceEq : caller.inst=RepairedInitialization.inst)
    (w : HostWorld) (registers byte : I32) (outputRoom : w.output.length<262144)
    (full : 524288≤w.events.length) (noMutations : w.mutations=[]) :
    BrowserFailedExecution b
      ⟨RepairedReader.BrowserWarmup.restored options,caller,[const32 registers,const32 byte,.basic (.call 32)],w⟩
      ⟨RepairedReader.BrowserWarmup.restored options,
        emittedWorld (hitWorld w (if byte=13 then 38 else 39)) byte,.eventLimit⟩ := by
  exact put_event_limit_failure (restoredPut options) b (RepairedReader.BrowserWarmup.restored options)
    caller w registers byte instanceEq (RepairedReader.BrowserWarmup.restored_state options).funcs
    outputRoom full noMutations

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.initialized_put_output_limit_failure
#print axioms SectorLisp.WasmBridge.initialized_put_event_limit_failure
