import SectorLispWasm.AllocFailure
import SectorLispWasm.RepairedBrowserWarmup

namespace SectorLisp.WasmBridge
open Wasm IrisWasm

private def initializedAllocContext (options : RepairedReader.BrowserWarmup.Options)
    (zero : options.heapLimit=0) (positive : 0<options.fuel) :
    AllocFailureContext (RepairedReader.BrowserWarmup.restored options) RepairedInitialization.inst 0 := by
  have state := RepairedReader.BrowserWarmup.restored_state options
  have funcs := state.funcs
  let env := (RepairedReader.BrowserWarmup.runtime options).toReadRuntime
  refine {
    countIndex := 1,limitIndex := 5,fuelIndex := 3,stepsIndex := 4,
    tickAddress := 6,requireAddress := 5,abortAddress := 4,
    countGlobal := {env.countTemplate with val := .int32 (BitVec.ofNat 32 0)},
    limitGlobal := {env.heapLimitTemplate with val := .int32 (BitVec.ofNat 32 options.heapLimit)},
    fuelGlobal := {env.fuelTemplate with val := .int32 (BitVec.ofNat 32 options.fuel)},
    stepsGlobal := {env.stepsTemplate with val := .int32 0},
    limit := BitVec.ofNat 32 options.heapLimit,fuel := BitVec.ofNat 32 options.fuel,steps := 0,
    countBinding := rfl,limitBinding := rfl,fuelBinding := rfl,stepsBinding := rfl,
    countLookup := state.countLookup,limitLookup := state.heapLimitLookup,
    fuelLookup := state.fuelLookup,stepsLookup := state.stepsLookup,
    countValue := rfl,limitValue := rfl,fuelValue := rfl,stepsValue := rfl,
    fuelSteps := by decide,fuelCount := by decide,stepsCount := by decide,
    fuelLimit := by decide,stepsLimit := by decide,
    nonzero := ?_,nextFits := by decide,full := ?_,
    tickBinding := rfl,tickClosure := ?_,requireBinding := rfl,requireClosure := ?_,
    abortBinding := rfl,abortClosure := ?_ }
  · intro equal
    have bound := options.fuelBound
    have word : (BitVec.ofNat 32 options.fuel).toNat=options.fuel := Nat.mod_eq_of_lt (by omega)
    rw [equal] at word
    change 0=options.fuel at word
    omega
  · simp [zero]
  · rw [funcs];rfl
  · rw [funcs];rfl
  · rw [funcs];rfl

/-- Exact store after the real allocator's one tick, before its capacity abort. -/
def initializedAllocTicked (options : RepairedReader.BrowserWarmup.Options) : StoreRecord :=
  let env := (RepairedReader.BrowserWarmup.runtime options).toReadRuntime
  tickStore (RepairedReader.BrowserWarmup.restored options) 3 4
    {env.fuelTemplate with val := .int32 (BitVec.ofNat 32 options.fuel)}
    {env.stepsTemplate with val := .int32 0} (BitVec.ofNat 32 options.fuel) 0

/-- Current restored initialized store with configured heap_limit0 rejects its
first full alloc12 call after exactly one tick, for arbitrary raw arguments.
All actual native/import/global bindings are derived; no future run is supplied. -/
theorem initialized_alloc_zero_capacity (options : RepairedReader.BrowserWarmup.Options)
    (zero : options.heapLimit=0) (positive : 0<options.fuel) (b : HostBindings)
    (caller : Frame) (instanceEq : caller.inst=RepairedInitialization.inst)
    (car cdr : I32) (world : HostWorld) :
    ∃ actions out, BrowserRun b actions
      ⟨RepairedReader.BrowserWarmup.restored options,caller,[const32 car,const32 cdr,.basic (.call 12)],world⟩
      ⟨initializedAllocTicked options,caller,out,world⟩ ∧
      ∀ later final, BrowserRun b later ⟨initializedAllocTicked options,caller,out,world⟩ final →
        later=[] ∧ final=⟨initializedAllocTicked options,caller,out,world⟩ := by
  have state := RepairedReader.BrowserWarmup.restored_state options
  have funcs := state.funcs
  exact alloc_call_capacity_terminal b (RepairedReader.BrowserWarmup.restored options) caller
    RepairedInitialization.inst 0 12 car cdr (initializedAllocContext options zero positive)
    (by rw [instanceEq];rfl) (by rw [funcs];rfl) world

/-- Fuel decrements once, steps becomes1, heap count stays0 and the whole memory
stays unchanged at the initialized capacity failure. -/
theorem initialized_alloc_capacity_observations (options : RepairedReader.BrowserWarmup.Options)
    (zero : options.heapLimit=0) (positive : 0<options.fuel) :
    (initializedAllocTicked options).globals[3]?=some
      {((RepairedReader.BrowserWarmup.runtime options).toReadRuntime).fuelTemplate with
        val := .int32 (BitVec.ofNat 32 options.fuel-1)} ∧
    (initializedAllocTicked options).globals[4]?=some
      {((RepairedReader.BrowserWarmup.runtime options).toReadRuntime).stepsTemplate with val := .int32 1} ∧
    (initializedAllocTicked options).globals[1]?=some
      {((RepairedReader.BrowserWarmup.runtime options).toReadRuntime).countTemplate with val := .int32 (BitVec.ofNat 32 0)} ∧
    (initializedAllocTicked options).mems=(RepairedReader.BrowserWarmup.restored options).mems := by
  have obs := (initializedAllocContext options zero positive).ticked_observations
  exact ⟨obs.1,obs.2.1,obs.2.2.1,obs.2.2.2.2.1⟩

end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.initialized_alloc_zero_capacity
#print axioms SectorLisp.WasmBridge.initialized_alloc_capacity_observations
