import SectorLispWasm.CollectEntry

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Concrete state at collect return, using the compacted logical heap and reduced frontier. -/
structure CollectedState (env : CopyRuntime) (heap : Heap) (next fuel : Nat)
    (steps : I32) (s : StoreRecord) (m : Memory) : Prop where
  funcs : s.funcs = env.funcs
  countLookup : s.globals[1]? = some {env.countTemplate with val := .int32 (BitVec.ofNat 32 next)}
  fuelLookup : s.globals[3]? = some {env.fuelTemplate with val := .int32 (BitVec.ofNat 32 fuel)}
  stepsLookup : s.globals[4]? = some {env.stepsTemplate with val := .int32 steps}
  limitLookup : s.globals[5]? = some env.limitGlobal
  fuelFits : fuel < 4294967296
  nextBound : next ≤ env.limit
  memory : s.mems[0]? = some m
  address : m.type.address = .i32
  pages : ∃ old, lengthMem m = old*pageSize ∧ old ≤ env.maxPages
  maximum : m.type.limits.max.all (env.maxPages ≤ ·) = true
  covers : cellAddress next ≤ lengthMem m
  stored : HeapStored heap next (memoryView m.data)
  fresh : FreshFrom heap next

/-- Movement preserves resources; only the actual final count update reduces the frontier. -/
theorem collect_state_after_move {env : CopyRuntime} {src heap : Heap} {mark base next fuel : Nat}
    {steps : I32} {s s' : StoreRecord} {f f' : Frame} {m m' : Memory}
    (state : CopyRuntimeState env src heap mark base next fuel steps s m)
    (move : MoveResult (stagingHeap src heap mark base) mark base (next-base) s f m s' f' m')
    (stored : HeapStored (C.compactHeap heap mark base (next-base)) (mark+(next-base)) (memoryView m'.data)) :
    CollectedState env (C.compactHeap heap mark base (next-base)) (mark+(next-base)) fuel steps
      (writeGlobal s' 1 {env.countTemplate with val := .int32 (BitVec.ofNat 32 next)}
        (.int32 (BitVec.ofNat 32 (mark+(next-base))))) m' := by
  have lookup : s'.globals[1]? = some {env.countTemplate with val := .int32 (BitVec.ofNat 32 next)} := by
    rw [move.globals]; exact state.countLookup
  have bound : mark+(next-base) ≤ next := by have a := state.order; have b := state.lower; omega
  refine {
    funcs := move.funcs.trans state.funcs
    countLookup := global_write_lookup s' 1 _ _ lookup
    fuelLookup := ?_
    stepsLookup := ?_
    limitLookup := ?_
    fuelFits := state.fuelFits
    nextBound := Nat.le_trans bound state.nextBound
    memory := move.memory
    address := move.typeEq ▸ state.address
    pages := ?_
    maximum := move.typeEq ▸ state.maximum
    covers := ?_
    stored := stored
    fresh := C.compactHeap_fresh heap mark base (next-base) }
  · rw [global_write_other s' 1 3 _ _ (by decide),move.globals]; exact state.fuelLookup
  · rw [global_write_other s' 1 4 _ _ (by decide),move.globals]; exact state.stepsLookup
  · rw [global_write_other s' 1 5 _ _ (by decide),move.globals]; exact state.limitLookup
  · obtain ⟨old,length,cap⟩ := state.pages
    exact ⟨old,move.length.trans length,cap⟩
  · rw [move.length]
    have covers := state.covers
    unfold cellAddress at covers ⊢
    omega

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.collect_state_after_move
