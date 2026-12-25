import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedReadAtomSimulation
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm

/-- Every permitted normal host reply retains the original input buffer and mutation configuration.
This follows from the five concrete import contracts, not an arbitrary host-frame assumption. -/
theorem browser_reply_reader_frame (b : HostBindings) (index : Nat) (args : List Wasm.Value)
    (s : StoreRecord) (w : HostWorld) (reply : HostReply)
    (response : browserReply b index args s w=some reply) :
    reply.world.keys=w.keys ∧ reply.world.mutations=w.mutations := by
  unfold browserReply at response
  split at response
  · split at response <;> cases Option.some.inj response <;> exact ⟨rfl,rfl⟩
  · split at response
    · cases Option.some.inj response; exact ⟨rfl,rfl⟩
    · simp at response
  · cases mutation : applyHostMutations b w.events.length w.mutations s with
    | none => simp [mutation] at response
    | some s' =>
      simp only [mutation] at response
      split at response
      · cases Option.some.inj response; exact ⟨rfl,rfl⟩
      · simp at response
  · cases Option.some.inj response; exact ⟨rfl,rfl⟩
  · simp at response

theorem browser_step_reader_frame {b : HostBindings} {action : BrowserAction} {before after : BrowserConfig}
    (step : BrowserStep b action before after) :
    after.world.keys=before.world.keys ∧ after.world.mutations=before.world.mutations := by
  cases step with
  | internal machine => exact ⟨rfl,rfl⟩
  | host pending response => exact browser_reply_reader_frame _ _ _ _ _ _ response.2

theorem browser_run_reader_frame {b : HostBindings} {actions : List BrowserAction} {before after : BrowserConfig}
    (run : BrowserRun b actions before after) :
    after.world.keys=before.world.keys ∧ after.world.mutations=before.world.mutations := by
  induction run with
  | refl => exact ⟨rfl,rfl⟩
  | tail path step ih =>
    have last:=browser_step_reader_frame step
    exact ⟨last.1.trans ih.1,last.2.trans ih.2⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.browser_reply_reader_frame
#print axioms SectorLisp.WasmBridge.RepairedReader.browser_step_reader_frame
#print axioms SectorLisp.WasmBridge.RepairedReader.browser_run_reader_frame
