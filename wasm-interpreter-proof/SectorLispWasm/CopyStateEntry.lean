import SectorLispWasm.CopyAllocState
import SectorLispWasm.CopyStart

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- The recursive native prefix obtains its loads and all resource hypotheses from the invariant.
It stops before the first recursive call; no recursive execution premise is introduced. -/
theorem CopyRuntimeState.recursiveEntry {env : CopyRuntime} {src heap : Heap} {mark base next fuel : Nat}
    {steps : I32} {s : StoreRecord} {m : Memory}
    (state : CopyRuntimeState env src heap mark base next fuel steps s m) (positive : 0 < fuel)
    (b : HostBindings) (caller : Frame) (sameInstance : caller.inst = env.inst) (world : HostWorld)
    (index : Nat) (p q : Ptr) (new : mark ≤ index) (source : index < base)
    (found : src index = some (p,q)) :
    (∃ acts, BrowserRun b acts
      ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (BitVec.ofNat 32 base),
        const32 (runtimeWord (.cell index)),.basic (.call 15)],world⟩
      ⟨copyTickStore env s fuel steps,caller,
        [.local 1 (copyReadyFrame (copyCallFrame env.inst (BitVec.ofNat 32 mark)
            (BitVec.ofNat 32 base) (runtimeWord (.cell index))) index p q)
          [.label 1 [] (toEList (CopyBody.recurseCode.drop 20))]],
        {world with rules := if (24 : I32) ∈ world.rules then world.rules else 24::world.rules}⟩) ∧
    CopyRuntimeState env src heap mark base next (fuel-1) (steps+1)
      (copyTickStore env s fuel steps) m := by
  have baseFits : base < 4294967296 := by
    have lower := state.lower
    have bound := state.nextBound
    have fits := env.limitFits
    omega
  have markFits : mark < 4294967296 := by have order := state.order; omega
  have allocated : index < next := by have lower := state.lower; omega
  have encoded : 32768+4*index < 4294967296 := by
    have bound := state.nextBound
    have address := env.addressBound
    unfold cellAddress at address
    omega
  have address : cellAddress index < 4294967296 := by
    have bound := state.nextBound
    have address := env.addressBound
    unfold cellAddress at address ⊢
    omega
  have covers : cellAddress index+8 ≤ lengthMem m := by
    have cap := state.covers
    unfold cellAddress at cap ⊢
    omega
  have actualFound : stagingHeap src heap mark base index = some (p,q) :=
    (staging_heap_source src heap mark base index source).trans found
  let ctx := state.tickContext positive
  refine ⟨?_,state.afterTick positive⟩
  simpa only [ctx,CopyRuntimeState.tickContext,copyTickStore] using
    copy_native_recursive_prefix b s caller env.inst world m (stagingHeap src heap mark base) next index
      (BitVec.ofNat 32 mark) (BitVec.ofNat 32 base) p q env.copyAddress env.hitAddress ctx encoded
      (by simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt markFits] using new)
      (by simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt baseFits] using source)
      (by rw [sameInstance]; exact env.copyBinding)
      (by rw [state.funcs]; exact env.copyClosure) env.hitBinding
      (by rw [state.funcs]; exact env.hitClosure) env.memoryBinding state.memory state.stored
      allocated actualFound address covers

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.CopyRuntimeState.recursiveEntry
