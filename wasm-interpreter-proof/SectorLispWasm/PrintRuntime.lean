import SectorLispWasm.NameControl
import SectorLispWasm.Tick

namespace SectorLisp.WasmBridge
open Wasm

/-- Concrete print_name and tick/guard closures, with the original counter indices. -/
structure PrintRuntime extends PutRuntime where
  nameAddress : Nat
  tickAddress : Nat
  requireAddress : Nat
  fuelTemplate : Global
  stepsTemplate : Global
  nameBinding : inst.funcs[33]? = some nameAddress
  nameClosure : funcs[nameAddress]? = some
    (.funcNative inst (.tf [.i32,.i32] [.i32]) [.i32] PrintBody.name)
  tickBinding : inst.funcs[6]? = some tickAddress
  tickClosure : funcs[tickAddress]? = some (.funcNative inst (.tf [] []) [] GuardBody.tickBody)
  requireBinding : inst.funcs[5]? = some requireAddress
  requireClosure : funcs[requireAddress]? = some (.funcNative inst (.tf [.i32,.i32,.i32] []) [] GuardBody.requireBody)
  fuelBinding : inst.globs[3]? = some 3
  stepsBinding : inst.globs[4]? = some 4
  memoryBinding : inst.memory[0]? = some 0

/-- Finite counter and memory representation; no function execution is assumed. -/
structure PrintRuntimeState (env : PrintRuntime) (fuel : Nat) (steps : I32) (s : StoreRecord) (m : Memory) : Prop where
  funcs : s.funcs = env.funcs
  fuelLookup : s.globals[3]? = some {env.fuelTemplate with val := .int32 (BitVec.ofNat 32 fuel)}
  stepsLookup : s.globals[4]? = some {env.stepsTemplate with val := .int32 steps}
  fuelFits : fuel < 4294967296
  memory : s.mems[0]? = some m

def printTickStore (env : PrintRuntime) (s : StoreRecord) (fuel : Nat) (steps : I32) : StoreRecord :=
  tickStore s 3 4 {env.fuelTemplate with val := .int32 (BitVec.ofNat 32 fuel)}
    {env.stepsTemplate with val := .int32 steps} (BitVec.ofNat 32 fuel) steps

/-- An actual tick retains memory/closures and consumes exactly one fuel unit. -/
theorem PrintRuntimeState.afterTick {env : PrintRuntime} {fuel : Nat} {steps : I32}
    {s : StoreRecord} {m : Memory} (state : PrintRuntimeState env fuel steps s m) (positive : 0 < fuel) :
    PrintRuntimeState env (fuel-1) (steps+1) (printTickStore env s fuel steps) m := by
  have subtract : BitVec.ofNat 32 fuel - 1 = BitVec.ofNat 32 (fuel-1) := by
    simpa using (BitVec.ofNat_sub_ofNat_of_le fuel 1 (by decide) positive)
  obtain ⟨fuelResult,stepsResult,memoryResult,funcsResult,_⟩ :=
    tickStore_observations s 3 4
      {env.fuelTemplate with val := .int32 (BitVec.ofNat 32 fuel)}
      {env.stepsTemplate with val := .int32 steps}
      (BitVec.ofNat 32 fuel) steps state.fuelLookup state.stepsLookup (by decide)
  refine ⟨funcsResult.trans state.funcs,?_,?_,by have h := state.fuelFits; omega,?_⟩
  · simpa only [printTickStore,subtract] using fuelResult
  · simpa only [printTickStore] using stepsResult
  · change (printTickStore env s fuel steps).mems[0]? = some m
    rw [show (printTickStore env s fuel steps).mems = s.mems from memoryResult]
    exact state.memory

/-- The concrete native tick call supplies that transition, rather than assuming a callee theorem. -/
theorem PrintRuntimeState.tickExecution {env : PrintRuntime} {fuel : Nat} {steps : I32}
    {s : StoreRecord} {m : Memory} (state : PrintRuntimeState env fuel steps s m) (positive : 0 < fuel)
    (caller : Frame) (instanceEq : caller.inst = env.inst) :
    ReduceTrans (s,caller,[.basic (.call 6)]) (printTickStore env s fuel steps,caller,[]) ∧
    PrintRuntimeState env (fuel-1) (steps+1) (printTickStore env s fuel steps) m := by
  have nonzero : BitVec.ofNat 32 fuel ≠ 0 := by
    intro zero
    have equal := congrArg BitVec.toNat zero
    have bound := state.fuelFits
    simp only [BitVec.toNat_ofNat] at equal
    change fuel % 4294967296 = 0 at equal
    omega
  refine ⟨?_,state.afterTick positive⟩
  exact tick_call_execution s caller env.inst env.tickAddress 3 4 env.requireAddress
    {env.fuelTemplate with val := .int32 (BitVec.ofNat 32 fuel)}
    {env.stepsTemplate with val := .int32 steps} (BitVec.ofNat 32 fuel) steps
    (by rw [instanceEq]; exact env.tickBinding) (by rw [state.funcs]; exact env.tickClosure)
    env.fuelBinding env.stepsBinding state.fuelLookup state.stepsLookup rfl rfl (by decide) nonzero
    env.requireBinding (by rw [state.funcs]; exact env.requireClosure)

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.PrintRuntimeState.afterTick
#print axioms SectorLisp.WasmBridge.PrintRuntimeState.tickExecution
