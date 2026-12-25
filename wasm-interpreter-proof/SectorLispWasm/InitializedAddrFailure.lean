import SectorLispWasm.AddrFailure
import SectorLispWasm.RepairedBrowserWarmup

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

/-- The restored shipped module rejects an atomic pointer whose four-byte
field span crosses 32768, before loading either field. All code/import bindings
come from that initialized store. Store, caller and host observations remain
unchanged, and every subsequent normal continuation is empty. -/
theorem initialized_addr_atom_failure (options : RepairedReader.BrowserWarmup.Options)
    (b : HostBindings) (caller : Frame) (instanceEq : caller.inst=RepairedInitialization.inst)
    (p : I32) (atom : p.toNat<32768) (outside : 32768≤p.toNat+3) (world : HostWorld) :
    ∃ actions out, BrowserRun b actions
      ⟨RepairedReader.BrowserWarmup.restored options,caller,[const32 p,.basic (.call 9)],world⟩
      ⟨RepairedReader.BrowserWarmup.restored options,caller,out,world⟩ ∧
      ∀ later final, BrowserRun b later
        ⟨RepairedReader.BrowserWarmup.restored options,caller,out,world⟩ final →
        later=[] ∧ final=⟨RepairedReader.BrowserWarmup.restored options,caller,out,world⟩ := by
  have state := RepairedReader.BrowserWarmup.restored_state options
  have funcs := state.funcs
  apply addr_atom_call_failure_terminal b (RepairedReader.BrowserWarmup.restored options) caller
    RepairedInitialization.inst p 9 5 4 atom outside
  · rw [instanceEq];rfl
  · rw [funcs];rfl
  · rfl
  · rw [funcs];rfl
  · rfl
  · rw [funcs];rfl

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.initialized_addr_atom_failure
