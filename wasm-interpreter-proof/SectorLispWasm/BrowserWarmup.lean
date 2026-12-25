import SectorLispWasm.WarmupCore

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

namespace SectorLisp.WasmBridge.BrowserWarmup
open Wasm SlispCompiler.Wasm

/-- The integer ranges accepted by interpreter.js before its constructor warm-up. -/
structure Options where
  fuel : Nat
  heapLimit : Nat
  atomLimit : Nat
  fuelBound : fuel ≤ 10000000
  heapBound : heapLimit ≤ 1000000
  atomBound : atomLimit ≤ 32768

def defaults : Options := ⟨1000000,1000000,32768,by decide,by decide,by decide⟩

/-- Existing actual closure/index profiles with the accepted configurable limits.
No executable correctness field is introduced. -/
def runtime (options : Options) : CurrentEvaluatorRuntime :=
  { InitialProfiles.evaluator with
    heapLimit := options.heapLimit
    atomLimit := options.atomLimit
    heapLimitFits := by have h := options.heapBound; omega
    atomLimitFits := by have h := options.atomBound; omega }

/-- Host configuration writes only the three actual mutable exported globals. -/
def configured (options : Options) : StoreRecord :=
  { InitializedStore.store with globals :=
    ((InitializedStore.store.globals.set 3 ⟨.mut,.int32 (BitVec.ofNat 32 options.fuel)⟩).set 5 ⟨.mut,.int32 (BitVec.ofNat 32 options.heapLimit)⟩).set 6 ⟨.mut,.int32 (BitVec.ofNat 32 options.atomLimit)⟩ }

theorem configured_globals (options : Options) :
    (configured options).globals =
      ((ModuleInitialization.allocated.globals.set 3 ⟨.mut,.int32 (BitVec.ofNat 32 options.fuel)⟩).set
        5 ⟨.mut,.int32 (BitVec.ofNat 32 options.heapLimit)⟩).set
        6 ⟨.mut,.int32 (BitVec.ofNat 32 options.atomLimit)⟩ := by
  unfold configured
  rw [InitializedStore.frame.2.2]

theorem configured_state (options : Options) :
    ReadRuntimeState (runtime options).toReadRuntime 0 options.fuel 478 0 0 0 0
      (configured options) InitialData.memory := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,by decide,?_,?_⟩,?_,?_,?_,by decide⟩
  · exact InitializedStore.frame.1
  · rw [configured_globals]; rfl
  · rw [configured_globals]; rfl
  · rw [configured_globals]; rfl
  · rw [configured_globals]; rfl
  · rw [configured_globals]; rfl
  · rw [configured_globals]; rfl
  · have h := options.fuelBound; omega
  · exact InitialData.memory_lookup
  · rw [configured_globals]; rfl
  · rw [configured_globals]; rfl
  · rw [configured_globals]; rfl

/-- With all settings absent, configuration is exactly the original initialized store. -/
theorem defaults_configured : configured defaults = InitializedStore.store := by
  unfold configured
  rw [InitialData.store_memory]
  rfl

def prepared (options : Options) : StoreRecord := configured {options with fuel := 1, fuelBound := by decide}

/-- The actual host assignment fuel=1, after saving the configured fuel value. -/
theorem prepare_assignment (options : Options) :
    prepared options = writeGlobal (configured options) 3
      ⟨.mut,.int32 (BitVec.ofNat 32 options.fuel)⟩ (.int32 1) := by
  unfold prepared configured writeGlobal
  rw [InitialData.store_memory]
  rfl

theorem prepared_state (options : Options) :
    ReadRuntimeState (runtime options).toReadRuntime 0 1 478 0 0 0 0
      (prepared options) InitialData.memory :=
  configured_state {options with fuel := 1, fuelBound := by decide}

def ready (options : Options) : StoreRecord :=
  writeGlobal (prepared options) 9 ⟨.mut,.int32 0⟩
    (.int32 (BitVec.ofNat 32 (cellAddress options.heapLimit)))

def warmed (options : Options) : StoreRecord :=
  scanTickStore (runtime options).toScanRuntime (ready options) 1 0

/-- Exact host fuel restoration and steps reset after run36 returns normally. -/
def restored (options : Options) : StoreRecord :=
  writeGlobal (writeGlobal (warmed options) 3 ⟨.mut,.int32 0⟩
    (.int32 (BitVec.ofNat 32 options.fuel))) 4 ⟨.mut,.int32 1⟩ (.int32 0)

def finalStore (options : Options) : StoreRecord :=
  writeGlobal (configured options) 9 ⟨.mut,.int32 0⟩
    (.int32 (BitVec.ofNat 32 (cellAddress options.heapLimit)))

def restoreWorld (world : HostWorld) : HostWorld := {world with rules := []}

/-- The saved fuel and all other configured globals are restored; only scratch9 changes. -/
theorem restored_final (options : Options) : restored options = finalStore options := by
  simp only [restored,warmed,ready,prepared,configured,finalStore,scanTickStore,tickStore,writeGlobal]
  rw [InitialData.store_memory]
  rfl

/-- Warm-up hit bookkeeping is cleared without changing keys, position, I/O or mutations. -/
theorem restore_world (world : HostWorld) : restoreWorld (hitWorld world 0) = restoreWorld world := by
  rfl

/-- The complete actual run36 uses only one NIL tick, even at heap_limit=0.
No future run is assumed; all bindings come from the initialized module. -/
theorem native_run (options : Options) (b : HostBindings) (world : HostWorld) (caller : Frame)
    (instanceEq : caller.inst = ModuleInitialization.inst) :
    ∃ actions, BrowserRun b actions
      ⟨prepared options,caller,[.basic (.call 36)],world⟩
      ⟨warmed options,caller,[const32 0],hitWorld world 0⟩ ∧
    ReadRuntimeState (runtime options).toReadRuntime 0 0 478 1 0 0
      (BitVec.ofNat 32 (cellAddress options.heapLimit)) (warmed options) InitialData.memory := by
  have initial : (prepared options).globals[0]? = some ⟨.immut,.int32 0⟩ := by
    rw [show prepared options = configured {options with fuel := 1, fuelBound := by decide} from rfl,
      configured_globals]
    rfl
  simpa only [ready,warmed,runtime, show InitialProfiles.evaluator.scratchTemplate.mut_ = .mut from rfl, BitVec.zero_add, BitVec.ofNat_eq_ofNat] using
    WarmupCore.run_call (runtime options).toEvalRuntime b (prepared options) caller InitialData.memory world
      0 478 0 0 0 0 (prepared_state options) instanceEq (by rfl) initial (by rfl) (by rfl)

/-- Actual allocated exports connect the host's named setters and run call to their indices. -/
theorem export_names : ModuleInitialization.exports = ModuleFields.exports := by rfl

/-- Full evaluator state after the host restores fuel/steps; source memory remains intact. -/
theorem restored_state (options : Options) : EvaluatorState (runtime options).toEvaluatorRuntime
    0 options.fuel 478 0 0 0 (BitVec.ofNat 32 (cellAddress options.heapLimit)) 0
      (restored options) InitialData.memory := by
  rw [restored_final]
  refine ⟨WarmupCore.after_scratch (configured_state options),?_,?_⟩
  · unfold finalStore
    rw [global_write_other _ 9 0 _ _ (by decide),configured_globals]; rfl
  · unfold finalStore
    rw [global_write_other _ 9 11 _ _ (by decide),configured_globals]; rfl

theorem scratch_bounds (options : Options) :
    65536 ≤ cellAddress options.heapLimit ∧ cellAddress options.heapLimit < 4294967296 := by
  have h := options.heapBound
  unfold cellAddress
  omega

/-- The browser may leave scratch beyond initial memory: run36's NIL execution
never loads it. Later READ growth/bounds remain part of the interpreter proof. -/
theorem restored_memory (options : Options) : (restored options).mems = InitializedStore.store.mems := by
  rw [restored_final]
  rfl

end SectorLisp.WasmBridge.BrowserWarmup

#print axioms SectorLisp.WasmBridge.BrowserWarmup.configured_globals
#print axioms SectorLisp.WasmBridge.BrowserWarmup.configured_state
#print axioms SectorLisp.WasmBridge.BrowserWarmup.defaults_configured
#print axioms SectorLisp.WasmBridge.BrowserWarmup.prepare_assignment
#print axioms SectorLisp.WasmBridge.BrowserWarmup.prepared_state
#print axioms SectorLisp.WasmBridge.BrowserWarmup.restored_final
#print axioms SectorLisp.WasmBridge.BrowserWarmup.restore_world
#print axioms SectorLisp.WasmBridge.BrowserWarmup.native_run
#print axioms SectorLisp.WasmBridge.BrowserWarmup.restored_state
#print axioms SectorLisp.WasmBridge.BrowserWarmup.scratch_bounds
#print axioms SectorLisp.WasmBridge.BrowserWarmup.restored_memory

#print axioms SectorLisp.WasmBridge.BrowserWarmup.export_names
