import SectorLispWasm.CopyStateSuffix
import SectorLispWasm.CopyPointer

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Source pointers use the original runtime atom/tag encoding and finite source domain. -/
def CopyPtrValid (base : Nat) : Ptr → Prop
  | .atom a => a < 32768
  | .cell a => a < base

def CopySourceValid (src : Heap) (base : Nat) : Prop :=
  ∀ a p q, src a = some (p,q) → a < base ∧ CopyPtrValid base p ∧ CopyPtrValid base q

/-- Complete actual atom call, with concrete post-tick invariant. -/
theorem CopyRuntimeState.atomExecution {env : CopyRuntime} {src heap : Heap} {mark base next fuel : Nat}
    {steps : I32} {s : StoreRecord} {m : Memory}
    (state : CopyRuntimeState env src heap mark base next fuel steps s m) (positive : 0 < fuel)
    (b : HostBindings) (caller : Frame) (sameInstance : caller.inst = env.inst) (world : HostWorld)
    (atom : Nat) (valid : atom < 32768) :
    (∃ acts, BrowserRun b acts
      ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 base),
        const32 (runtimeWord (.atom atom)),.basic (.call 15)],world⟩
      ⟨copyTickStore env s fuel steps,caller,[const32 (runtimeWord (.atom atom))],
        {world with rules := if (22 : I32) ∈ world.rules then world.rules else 22::world.rules}⟩) ∧
    CopyRuntimeState env src heap mark base next (fuel-1) (steps+1)
      (copyTickStore env s fuel steps) m := by
  let ctx := state.tickContext positive
  refine ⟨?_,state.afterTick positive⟩
  have atomTag : (runtimeWord (.atom atom)).toNat < 32768 := by
    rw [runtimeWord_toNat (show Encodable (.atom atom) from valid)]
    exact valid
  simpa only [ctx,CopyRuntimeState.tickContext,copyTickStore] using
    copy_atom_call b s caller env.inst world (BitVec.ofNat 32 mark) (BitVec.ofNat 32 base)
      (runtimeWord (.atom atom)) env.copyAddress env.hitAddress ctx atomTag
      (by rw [sameInstance]; exact env.copyBinding)
      (by rw [state.funcs]; exact env.copyClosure) env.hitBinding
      (by rw [state.funcs]; exact env.hitClosure)

/-- Complete actual old-source-pointer call with the exact pointer and post-tick state. -/
theorem CopyRuntimeState.oldExecution {env : CopyRuntime} {src heap : Heap} {mark base next fuel : Nat}
    {steps : I32} {s : StoreRecord} {m : Memory}
    (state : CopyRuntimeState env src heap mark base next fuel steps s m) (positive : 0 < fuel)
    (b : HostBindings) (caller : Frame) (sameInstance : caller.inst = env.inst) (world : HostWorld)
    (index : Nat) (old : index < mark) :
    (∃ acts, BrowserRun b acts
      ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 base),
        const32 (runtimeWord (.cell index)),.basic (.call 15)],world⟩
      ⟨copyTickStore env s fuel steps,caller,[const32 (runtimeWord (.cell index))],
        {world with rules := if (23 : I32) ∈ world.rules then world.rules else 23::world.rules}⟩) ∧
    CopyRuntimeState env src heap mark base next (fuel-1) (steps+1)
      (copyTickStore env s fuel steps) m := by
  have markFits : mark < 4294967296 := by
    have order := state.order
    have lower := state.lower
    have bound := state.nextBound
    have fits := env.limitFits
    omega
  have encoded : 32768+4*index < 4294967296 := by
    have order := state.order
    have lower := state.lower
    have bound := state.nextBound
    have address := env.addressBound
    unfold cellAddress at address
    omega
  let ctx := state.tickContext positive
  refine ⟨?_,state.afterTick positive⟩
  simpa only [ctx,CopyRuntimeState.tickContext,copyTickStore] using
    copy_old_source_call b s caller env.inst world mark base index env.copyAddress env.hitAddress
      ctx encoded markFits old (by rw [sameInstance]; exact env.copyBinding)
      (by rw [state.funcs]; exact env.copyClosure) env.hitBinding
      (by rw [state.funcs]; exact env.hitClosure)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.CopyRuntimeState.atomExecution
#print axioms SectorLisp.WasmBridge.CopyRuntimeState.oldExecution
