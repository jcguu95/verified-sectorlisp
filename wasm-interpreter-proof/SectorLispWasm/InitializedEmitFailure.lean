import SectorLispWasm.EmitFailure
import SectorLispWasm.RepairedBrowserWarmup

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- Output exhaustion in the current restored module, with the existing
accumulated host output supplied as initial state, not as a future result. -/
theorem initialized_emit_character_output_failure (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (instanceEq : caller.inst=RepairedInitialization.inst)
    (w : HostWorld) (byte : I32) (full : 262144≤w.output.length) :
    BrowserFailedExecution b
      ⟨RepairedReader.BrowserWarmup.restored options,caller,[const32 byte,.basic (.call 24)],w⟩
      ⟨RepairedReader.BrowserWarmup.restored options,
        {hitWorld w (if byte=13 then 38 else 39) with output := w.output++[byte]},.outputLimit⟩ := by
  exact emit_character_output_failure (RepairedReader.BrowserWarmup.runtime options).toOutputRuntime b
    (RepairedReader.BrowserWarmup.restored options) caller w byte instanceEq
    (RepairedReader.BrowserWarmup.restored_state options).funcs full

/-- Event exhaustion in the same actual initialized module retains hit, byte
and first event. Later LF/caller instructions cannot resume normally. -/
theorem initialized_emit_character_event_limit_failure (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (instanceEq : caller.inst=RepairedInitialization.inst)
    (w : HostWorld) (byte : I32) (outputRoom : w.output.length<262144)
    (full : 524288≤w.events.length) (noMutations : w.mutations=[]) :
    BrowserFailedExecution b
      ⟨RepairedReader.BrowserWarmup.restored options,caller,[const32 byte,.basic (.call 24)],w⟩
      ⟨RepairedReader.BrowserWarmup.restored options,
        emittedWorld (hitWorld w (if byte=13 then 38 else 39)) byte,.eventLimit⟩ := by
  exact emit_character_event_limit_failure (RepairedReader.BrowserWarmup.runtime options).toOutputRuntime b
    (RepairedReader.BrowserWarmup.restored options) caller w byte instanceEq
    (RepairedReader.BrowserWarmup.restored_state options).funcs outputRoom full noMutations

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.initialized_emit_character_output_failure
#print axioms SectorLisp.WasmBridge.initialized_emit_character_event_limit_failure
