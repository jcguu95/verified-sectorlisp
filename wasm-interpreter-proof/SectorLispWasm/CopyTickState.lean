import SectorLispWasm.CopyRuntime

namespace SectorLisp.WasmBridge
open Wasm SlispCompiler.Wasm

/-- Canonical concrete store after one successful machine tick. -/
def copyTickStore (env : CopyRuntime) (s : StoreRecord) (fuel : Nat) (steps : I32) : StoreRecord :=
  tickStore s 3 4 {env.fuelTemplate with val := .int32 (BitVec.ofNat 32 fuel)}
    {env.stepsTemplate with val := .int32 steps} (BitVec.ofNat 32 fuel) steps

/-- A real tick preserves the recursive memory invariant and consumes exactly one fuel unit. -/
theorem CopyRuntimeState.afterTick {env : CopyRuntime} {src heap : Heap} {mark base next fuel : Nat}
    {steps : I32} {s : StoreRecord} {m : Memory}
    (state : CopyRuntimeState env src heap mark base next fuel steps s m) (positive : 0 < fuel) :
    CopyRuntimeState env src heap mark base next (fuel-1) (steps+1)
      (copyTickStore env s fuel steps) m := by
  have subtract : BitVec.ofNat 32 fuel - 1 = BitVec.ofNat 32 (fuel-1) := by
    have one : 1 ≤ fuel := positive
    simpa using (BitVec.ofNat_sub_ofNat_of_le fuel 1 (by decide) one)
  obtain ⟨fuelResult,stepsResult,memoryResult,funcsResult,_⟩ :=
    tickStore_observations s 3 4
      {env.fuelTemplate with val := .int32 (BitVec.ofNat 32 fuel)}
      {env.stepsTemplate with val := .int32 steps}
      (BitVec.ofNat 32 fuel) steps state.fuelLookup state.stepsLookup (by decide)
  refine {
    funcs := funcsResult.trans state.funcs
    countLookup := ?_
    fuelLookup := ?_
    stepsLookup := ?_
    limitLookup := ?_
    fuelFits := by have bound := state.fuelFits; omega
    nextBound := state.nextBound
    memory := ?_
    address := state.address
    pages := state.pages
    maximum := state.maximum
    covers := state.covers
    stored := state.stored
    fresh := state.fresh
    order := state.order
    lower := state.lower }
  · unfold copyTickStore tickStore
    rw [global_write_other _ 4 1 _ _ (by decide),global_write_other _ 3 1 _ _ (by decide)]
    exact state.countLookup
  · simpa only [copyTickStore,subtract] using fuelResult
  · simpa only [copyTickStore] using stepsResult
  · unfold copyTickStore tickStore
    rw [global_write_other _ 4 5 _ _ (by decide),global_write_other _ 3 5 _ _ (by decide)]
    exact state.limitLookup
  · change (copyTickStore env s fuel steps).mems[0]? = some m
    rw [show (copyTickStore env s fuel steps).mems = s.mems from memoryResult]
    exact state.memory

/-- Actual native tick call supplies the state transition, without a callee execution assumption. -/
theorem CopyRuntimeState.tickExecution {env : CopyRuntime} {src heap : Heap} {mark base next fuel : Nat}
    {steps : I32} {s : StoreRecord} {m : Memory}
    (state : CopyRuntimeState env src heap mark base next fuel steps s m) (positive : 0 < fuel)
    (caller : Frame) (sameInstance : caller.inst = env.inst) :
    ReduceTrans (s,caller,[.basic (.call 6)]) (copyTickStore env s fuel steps,caller,[]) ∧
    CopyRuntimeState env src heap mark base next (fuel-1) (steps+1)
      (copyTickStore env s fuel steps) m := by
  let ctx := state.tickContext positive
  refine ⟨?_,state.afterTick positive⟩
  exact tick_call_execution s caller env.inst env.tickAddress 3 4 env.requireAddress
    ctx.fuelGlobal ctx.stepsGlobal ctx.fuel ctx.steps
    (by rw [sameInstance]; exact env.tickBinding) ctx.tickClosure
    env.fuelBinding env.stepsBinding ctx.fuelLookup ctx.stepsLookup
    ctx.fuelValue ctx.stepsValue ctx.distinct ctx.nonzero env.requireBinding ctx.requireClosure

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.CopyRuntimeState.afterTick
#print axioms SectorLisp.WasmBridge.CopyRuntimeState.tickExecution
