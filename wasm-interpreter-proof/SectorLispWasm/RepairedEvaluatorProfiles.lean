import SectorLispWasm.RepairedCertifiedCorrectness
import SectorLispWasm.RepairedBrowserWarmup
import SectorLispWasm.RepairedColdRead
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SectorLisp.WasmBridge.RepairedReader.Profiles
open Wasm SlispCompiler.Wasm
/-- All views below share this actual allocated/initialized READ/Eval runtime. -/
def base (options : SectorLisp.WasmBridge.BrowserWarmup.Options) : EvalRuntime := BrowserWarmup.runtime options

/-- The mutually recursive object34/list35 printer from the SAME module allocation. -/
def printer (options : SectorLisp.WasmBridge.BrowserWarmup.Options) : ListRuntime := {
  toOutputRuntime := (base options).toOutputRuntime
  putAddress := 32
  putBinding := by rfl
  putClosure := by rfl
  nameAddress := 33
  tickAddress := 6
  requireAddress := 5
  fuelTemplate := (base options).fuelTemplate
  stepsTemplate := (base options).stepsTemplate
  nameBinding := by rfl
  nameClosure := by rfl
  tickBinding := by rfl
  tickClosure := by rfl
  requireBinding := by rfl
  requireClosure := by rfl
  fuelBinding := by rfl
  stepsBinding := by rfl
  memoryBinding := by rfl
  objectAddress := 34
  objectBinding := by rfl
  objectClosure := by rfl
  listAddress := 35
  decodeAddress := 8
  addrAddress := 9
  carAddress := 10
  cdrAddress := 11
  countTemplate := (base options).countTemplate
  listBinding := by rfl
  listClosure := by rfl
  decodeBinding := by rfl
  decodeClosure := by rfl
  addrBinding := by rfl
  addrClosure := by rfl
  carBinding := by rfl
  carClosure := by rfl
  cdrBinding := by rfl
  cdrClosure := by rfl
  countBinding := by rfl
}

/-- Complete current evaluator helper bindings, including the repaired Evcon18
body, from actual allocation. No future run or recursive correctness is an input. -/
def evaluator (options : SectorLisp.WasmBridge.BrowserWarmup.Options) : CurrentEvaluatorRuntime := {
  toAssocRuntime := {
    toBindingRuntime := {
      toEvalRuntime := (base options)
      assocAddress := 13
      assocBinding := by rfl
      assocClosure := by rfl
      pairlisAddress := 14
      pairlisBinding := by rfl
      pairlisClosure := by rfl
    }
    field := (printer options).toFieldRuntime
    fieldInst := by rfl
    fieldFuncs := by rfl
    fieldCount := by rfl
  }
  evconAddress := 18
  applyAddress := 19
  applicationAddress := 20
  dynamicAddress := 21
  evconBinding := by rfl
  evconCode := EvconRepair.body
  evconClosure := by rfl
  applyBinding := by rfl
  applyClosure := by rfl
  applicationBinding := by rfl
  applicationClosure := by rfl
  dynamicBinding := by rfl
  dynamicClosure := by rfl
  initialTemplate := ⟨.immut,.int32 0⟩
  dynamicTemplate := ⟨.mut,.int32 0⟩
  initialBinding := by rfl
  dynamicBindingGlobal := by rfl
  currentEvcon := by rfl
}

/-- Actual copy15/alloc12/tick6 closures and the module's declared capacity.
Finite capacity facts are established here, not assumed in a source simulation. -/
def copier (options : SectorLisp.WasmBridge.BrowserWarmup.Options) : CopyRuntime := {
  inst := (base options).inst
  funcs := (base options).funcs
  copyAddress := 15
  tickAddress := 6
  requireAddress := 5
  ensureAddress := 7
  allocAddress := 12
  hitAddress := 3
  countTemplate := (base options).countTemplate
  fuelTemplate := (base options).fuelTemplate
  stepsTemplate := (base options).stepsTemplate
  limitGlobal := {(base options).heapLimitTemplate with val := .int32 (BitVec.ofNat 32 (base options).heapLimit)}
  limit := (base options).heapLimit
  maxPages := 2048
  countBinding := by rfl
  fuelBinding := by rfl
  stepsBinding := by rfl
  limitBinding := by rfl
  copyBinding := by rfl
  tickBinding := by rfl
  requireBinding := by rfl
  ensureBinding := by rfl
  allocBinding := by rfl
  hitBinding := by rfl
  memoryBinding := by rfl
  copyClosure := by rfl
  tickClosure := by rfl
  requireClosure := by rfl
  ensureClosure := by rfl
  allocClosure := by rfl
  hitClosure := by rfl
  limitValue := by rfl
  limitFits := by have h:=options.heapBound; change options.heapLimit<4294967296; omega
  addressBound := by have h:=options.heapBound; change cellAddress options.heapLimit+8+65535<4294967296; unfold cellAddress; omega
  pageBound := by have h:=options.heapBound; change ceilingPages (cellAddress options.heapLimit+8)≤2048; unfold ceilingPages cellAddress; omega
  pagesFit := by decide
}

def copyProfile (options : SectorLisp.WasmBridge.BrowserWarmup.Options) : EvaluatorCopyProfile (evaluator options).toEvaluatorRuntime := {
  runtime := (copier options)
  instanceEq := by rfl
  funcsEq := by rfl
  countEq := by rfl
  fuelEq := by rfl
  stepsEq := by rfl
  limitEq := by rfl
  limitGlobalEq := by rfl
}

theorem printer_bindings (options : SectorLisp.WasmBridge.BrowserWarmup.Options) : EvaluatorPrintBindings (evaluator options).toEvaluatorRuntime (printer options) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem read_runtime (options : SectorLisp.WasmBridge.BrowserWarmup.Options) : (evaluator options).toReadRuntime = (base options).toReadRuntime := rfl

/-- Both extra evaluator globals come from the actual repaired initialized store
and survive the proved current constructor warm-up and host restoration. -/
theorem evaluator_state (options : SectorLisp.WasmBridge.BrowserWarmup.Options) :
    EvaluatorState (evaluator options).toEvaluatorRuntime 0 options.fuel 478 0 0 0
      (BitVec.ofNat 32 (cellAddress options.heapLimit)) 0
      (BrowserWarmup.restored options) InitialData.memory := by
  refine ⟨BrowserWarmup.restored_state options,?_,?_⟩
  · rw [BrowserWarmup.restored_final]
    unfold BrowserWarmup.finalStore
    rw [global_write_other _ 9 0 _ _ (by decide),BrowserWarmup.configured_globals]; rfl
  · rw [BrowserWarmup.restored_final]
    unfold BrowserWarmup.finalStore
    rw [global_write_other _ 9 11 _ _ (by decide),BrowserWarmup.configured_globals]; rfl

theorem printer_state (options : SectorLisp.WasmBridge.BrowserWarmup.Options) :
    ListRuntimeState (printer options) 0 options.fuel 0
      (BrowserWarmup.restored options) InitialData.memory :=
  (evaluator_state options).toPrinter (printer_bindings options)

theorem collector_binding (options : SectorLisp.WasmBridge.BrowserWarmup.Options) :
    (copier options).inst.funcs[16]?=some 16 ∧ (copier options).funcs[16]?=some
      (.funcNative (copier options).inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body) :=
  ⟨rfl,rfl⟩

end SectorLisp.WasmBridge.RepairedReader.Profiles
#print axioms SectorLisp.WasmBridge.RepairedReader.Profiles.printer
#print axioms SectorLisp.WasmBridge.RepairedReader.Profiles.evaluator
#print axioms SectorLisp.WasmBridge.RepairedReader.Profiles.copier
#print axioms SectorLisp.WasmBridge.RepairedReader.Profiles.copyProfile
#print axioms SectorLisp.WasmBridge.RepairedReader.Profiles.printer_bindings
#print axioms SectorLisp.WasmBridge.RepairedReader.Profiles.read_runtime
#print axioms SectorLisp.WasmBridge.RepairedReader.Profiles.evaluator_state
#print axioms SectorLisp.WasmBridge.RepairedReader.Profiles.printer_state
#print axioms SectorLisp.WasmBridge.RepairedReader.Profiles.collector_binding
