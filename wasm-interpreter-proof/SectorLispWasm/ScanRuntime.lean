import SectorLispWasm.ScanReadPhase

namespace SectorLisp.WasmBridge
open Wasm

/-- The actual scanner closures and original global indices, shared by all recursive children.
This contains only concrete bindings/closures, not an execution or correctness premise. -/
structure ScanRuntime extends ReadKeyRuntime where
  tickAddress : Nat
  ensureAddress : Nat
  scanAddress : Nat
  fuelTemplate : Global
  stepsTemplate : Global
  countTemplate : Global
  cacheTemplate : Global
  pendingTemplate : Global
  scratchTemplate : Global
  cacheIndex : cacheAddress = 7
  tickBinding : inst.funcs[6]? = some tickAddress
  tickClosure : funcs[tickAddress]? = some (.funcNative inst (.tf [] []) [] GuardBody.tickBody)
  ensureBinding : inst.funcs[7]? = some ensureAddress
  ensureClosure : funcs[ensureAddress]? = some (.funcNative inst (.tf [.i32] []) [.i32,.i32] EnsureBody.body)
  scanBinding : inst.funcs[26]? = some scanAddress
  scanClosure : funcs[scanAddress]? = some (.funcNative inst (.tf [.i32] [.i32]) [.i32,.i32] ScanBody.body)
  countBinding : inst.globs[1]? = some 1
  fuelBinding : inst.globs[3]? = some 3
  stepsBinding : inst.globs[4]? = some 4
  pendingBinding : inst.globs[8]? = some 8
  scratchBinding : inst.globs[9]? = some 9
  memoryBinding : inst.memory[0]? = some 0

/-- Concrete machine state common to tick, append and key phases. Token bytes are represented
separately by TokenStored. Count and all global templates remain visible for Eval/GC integration. -/
structure ScanRuntimeState (env : ScanRuntime) (count fuel : Nat) (steps cache pending scratch : I32)
    (s : StoreRecord) (m : Memory) : Prop where
  funcs : s.funcs = env.funcs
  countLookup : s.globals[1]? = some {env.countTemplate with val := .int32 (BitVec.ofNat 32 count)}
  fuelLookup : s.globals[3]? = some {env.fuelTemplate with val := .int32 (BitVec.ofNat 32 fuel)}
  stepsLookup : s.globals[4]? = some {env.stepsTemplate with val := .int32 steps}
  cacheLookup : s.globals[7]? = some {env.cacheTemplate with val := .int32 cache}
  pendingLookup : s.globals[8]? = some {env.pendingTemplate with val := .int32 pending}
  scratchLookup : s.globals[9]? = some {env.scratchTemplate with val := .int32 scratch}
  countFits : count < 4294967296
  fuelFits : fuel < 4294967296
  memory : s.mems[0]? = some m

def scanTickStore (env : ScanRuntime) (s : StoreRecord) (fuel : Nat) (steps : I32) : StoreRecord :=
  tickStore s 3 4 {env.fuelTemplate with val := .int32 (BitVec.ofNat 32 fuel)}
    {env.stepsTemplate with val := .int32 steps} (BitVec.ofNat 32 fuel) steps

/-- The original tick consumes exactly one unit and retains cache, pending, scratch, count and memory. -/
theorem ScanRuntimeState.afterTick {env : ScanRuntime} {count fuel : Nat} {steps cache pending scratch : I32}
    {s : StoreRecord} {m : Memory} (state : ScanRuntimeState env count fuel steps cache pending scratch s m)
    (positive : 0 < fuel) :
    ScanRuntimeState env count (fuel-1) (steps+1) cache pending scratch (scanTickStore env s fuel steps) m := by
  have subtract : BitVec.ofNat 32 fuel-1 = BitVec.ofNat 32 (fuel-1) := by
    simpa using (BitVec.ofNat_sub_ofNat_of_le fuel 1 (by decide) positive)
  obtain ⟨fuelResult,stepsResult,memoryResult,funcsResult,_⟩ := tickStore_observations s 3 4
    {env.fuelTemplate with val := .int32 (BitVec.ofNat 32 fuel)} {env.stepsTemplate with val := .int32 steps}
    (BitVec.ofNat 32 fuel) steps state.fuelLookup state.stepsLookup (by decide)
  have other (j : Nat) (differentFuel : 3 ≠ j) (differentSteps : 4 ≠ j) :
      (scanTickStore env s fuel steps).globals[j]? = s.globals[j]? := by
    unfold scanTickStore tickStore
    rw [global_write_other _ 4 j _ _ differentSteps,global_write_other _ 3 j _ _ differentFuel]
  refine ⟨funcsResult.trans state.funcs,?_,?_,?_,?_,?_,?_,state.countFits,by have h:=state.fuelFits; omega,?_⟩
  · rw [other 1 (by decide) (by decide)]; exact state.countLookup
  · simpa only [scanTickStore,subtract] using fuelResult
  · simpa only [scanTickStore] using stepsResult
  · rw [other 7 (by decide) (by decide)]; exact state.cacheLookup
  · rw [other 8 (by decide) (by decide)]; exact state.pendingLookup
  · rw [other 9 (by decide) (by decide)]; exact state.scratchLookup
  · rw [show (scanTickStore env s fuel steps).mems=s.mems from memoryResult]; exact state.memory

/-- The shared invariant supplies all actual tick/require hypotheses. -/
def ScanRuntimeState.tickContext {env : ScanRuntime} {count fuel : Nat} {steps cache pending scratch : I32}
    {s : StoreRecord} {m : Memory} (state : ScanRuntimeState env count fuel steps cache pending scratch s m)
    (positive : 0 < fuel) : CopyTickContext s env.inst := by
  have nonzero : BitVec.ofNat 32 fuel ≠ 0 := by
    intro zero
    have equal := congrArg BitVec.toNat zero
    have bound := state.fuelFits
    simp only [BitVec.toNat_ofNat] at equal
    change fuel % 4294967296 = 0 at equal
    omega
  exact {
    tickAddress := env.tickAddress
    requireAddress := env.requireAddress
    fuelIndex := 3
    stepsIndex := 4
    fuelGlobal := {env.fuelTemplate with val := .int32 (BitVec.ofNat 32 fuel)}
    stepsGlobal := {env.stepsTemplate with val := .int32 steps}
    fuel := BitVec.ofNat 32 fuel
    steps := steps
    tickBinding := env.tickBinding
    tickClosure := by rw [state.funcs]; exact env.tickClosure
    requireBinding := env.requireBinding
    requireClosure := by rw [state.funcs]; exact env.requireClosure
    fuelBinding := env.fuelBinding
    stepsBinding := env.stepsBinding
    fuelLookup := state.fuelLookup
    stepsLookup := state.stepsLookup
    fuelValue := rfl
    stepsValue := rfl
    distinct := by decide
    nonzero := nonzero }


/-- The same shared invariant is retained by the actual two distinct key/pending writes. -/
theorem ScanRuntimeState.afterRead {env : ScanRuntime} {count fuel : Nat} {steps cache pending scratch key : I32}
    {s : StoreRecord} {m : Memory} (state : ScanRuntimeState env count fuel steps cache pending scratch s m) :
    ScanRuntimeState env count fuel steps key (normalizedCharacter key) scratch
      (scanReadStore env.toReadKeyRuntime s {env.cacheTemplate with val:=.int32 cache}
        {env.pendingTemplate with val:=.int32 pending} 8 key) m := by
  have cacheLookup : s.globals[env.cacheAddress]?=some {env.cacheTemplate with val:=.int32 cache} := by
    rw [env.cacheIndex]; exact state.cacheLookup
  obtain ⟨cacheResult,pendingResult,others,memoryResult,funcsResult,_⟩ := scanReadStore_observations
    env.toReadKeyRuntime s {env.cacheTemplate with val:=.int32 cache} {env.pendingTemplate with val:=.int32 pending}
    8 key cacheLookup state.pendingLookup (by rw [env.cacheIndex]; decide)
  refine ⟨funcsResult.trans state.funcs,?_,?_,?_,?_,?_,?_,state.countFits,state.fuelFits,?_⟩
  · rw [others 1 (by rw [env.cacheIndex]; decide) (by decide)]; exact state.countLookup
  · rw [others 3 (by rw [env.cacheIndex]; decide) (by decide)]; exact state.fuelLookup
  · rw [others 4 (by rw [env.cacheIndex]; decide) (by decide)]; exact state.stepsLookup
  · simpa only [env.cacheIndex] using cacheResult
  · exact pendingResult
  · rw [others 9 (by rw [env.cacheIndex]; decide) (by decide)]; exact state.scratchLookup
  · rw [memoryResult]; exact state.memory

/-- Scratch append changes only memory, so every tracked global/counter template is retained. -/
theorem ScanRuntimeState.afterAppend {env : ScanRuntime} {count fuel : Nat} {steps cache pending scratch length : I32}
    {s : StoreRecord} {m : Memory} (state : ScanRuntimeState env count fuel steps cache pending scratch s m)
    (f : Frame) (h : ScanAppendContext s f m scratch length) :
    ScanRuntimeState env count fuel steps cache pending scratch (scratchAppendStore s m scratch length pending)
      (scratchAppendMemory m scratch length pending) := by
  obtain ⟨memoryResult,globalsResult,funcsResult,_⟩ := scratchAppendStore_observations s f m scratch length pending h
  refine ⟨funcsResult.trans state.funcs,?_,?_,?_,?_,?_,?_,state.countFits,state.fuelFits,memoryResult⟩
  · rw [globalsResult]; exact state.countLookup
  · rw [globalsResult]; exact state.fuelLookup
  · rw [globalsResult]; exact state.stepsLookup
  · rw [globalsResult]; exact state.cacheLookup
  · rw [globalsResult]; exact state.pendingLookup
  · rw [globalsResult]; exact state.scratchLookup


end SectorLisp.WasmBridge
#print axioms SectorLisp.WasmBridge.ScanRuntimeState.afterTick
#print axioms SectorLisp.WasmBridge.ScanRuntimeState.tickContext
#print axioms SectorLisp.WasmBridge.ScanRuntimeState.afterRead
#print axioms SectorLisp.WasmBridge.ScanRuntimeState.afterAppend
