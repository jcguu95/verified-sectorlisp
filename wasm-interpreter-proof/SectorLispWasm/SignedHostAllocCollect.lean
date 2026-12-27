import SectorLispWasm.SignedHostMutations
import SectorLispWasm.AllocFull
import SectorLispWasm.CollectState

namespace SectorLisp.WasmBridge.SignedHost
open Wasm SlispCompiler.Wasm

/-- The actual full allocator's returned store derives the signed event
count bound internally from its successful limit guard and exact count update.
All ordered mutations and both normal/fault outcomes remain covered. -/
theorem allocation_event_outcome_matches (s : StoreRecord) (inst : Instance) (m : Memory)
    (next : Nat) (h : AllocContext s inst m next) (p q : Ptr)
    (b : HostBindings) (w : HostWorld) (kind a x c : I32)
    (countAddress : b.countAddress=h.countIndex) (accepted : h.limit.toNat≤1000000) :
    eventOutcome b (fullAllocStore s m next h p q) w kind a x c=
      browserOutcome b 2 [.int32 kind,.int32 a,.int32 x,.int32 c]
        (fullAllocStore s m next h p q) w := by
  have lookup := (fullAllocStore_observations s inst m next h p q).1
  have countLookup : (fullAllocStore s m next h p q).globals[b.countAddress]?=
      some {h.countGlobal with val := .int32 (BitVec.ofNat 32 (next+1))} := by
    rw [countAddress]
    exact lookup
  have countBound : (BitVec.ofNat 32 (next+1)).toNat≤h.limit.toNat := by
    rw [BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le (next+1) (2^32)) (by have room := h.room;omega)
  exact event_outcome_matches b (fullAllocStore s m next h p q) w
    {h.countGlobal with val := .int32 (BitVec.ofNat 32 (next+1))}
    (BitVec.ofNat 32 (next+1)) kind a x c h.limit.toNat countLookup rfl countBound accepted

/-- The exact collector return state supplies the exported count and its
reduced-frontier bound. No additional current-count premise is required to
match every signed event normal/fault outcome from this state. -/
theorem collected_event_outcome_matches (env : CopyRuntime) (heap : Heap)
    (next fuel : Nat) (steps : I32) (s : StoreRecord) (m : Memory)
    (state : CollectedState env heap next fuel steps s m)
    (b : HostBindings) (w : HostWorld) (kind a x c : I32)
    (countAddress : b.countAddress=1) (accepted : env.limit≤1000000) :
    eventOutcome b s w kind a x c=
      browserOutcome b 2 [.int32 kind,.int32 a,.int32 x,.int32 c] s w := by
  have countLookup : s.globals[b.countAddress]?=
      some {env.countTemplate with val := .int32 (BitVec.ofNat 32 next)} := by
    rw [countAddress]
    exact state.countLookup
  have countBound : (BitVec.ofNat 32 next).toNat≤env.limit := by
    rw [BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le next (2^32)) state.nextBound
  exact event_outcome_matches b s w
    {env.countTemplate with val := .int32 (BitVec.ofNat 32 next)}
    (BitVec.ofNat 32 next) kind a x c env.limit countLookup rfl countBound accepted

end SectorLisp.WasmBridge.SignedHost
#print axioms SectorLisp.WasmBridge.SignedHost.allocation_event_outcome_matches
#print axioms SectorLisp.WasmBridge.SignedHost.collected_event_outcome_matches
