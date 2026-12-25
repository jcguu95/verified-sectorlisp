import SectorLispWasm.InitialSource
import SectorLispWasm.CertifiedCorrectness

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SectorLisp.WasmBridge.InitialProfiles
open Wasm SlispCompiler.Wasm

/-- All views below share this actual allocated/initialized READ/Eval runtime. -/
def base : EvalRuntime := InitialRuntime.runtime InitialBuiltins.records InitialBuiltins.count

/-- The mutually recursive object34/list35 printer from the SAME module allocation. -/
def printer : ListRuntime := {
  toOutputRuntime := base.toOutputRuntime
  putAddress := 32
  putBinding := by rfl
  putClosure := by rfl
  nameAddress := 33
  tickAddress := 6
  requireAddress := 5
  fuelTemplate := base.fuelTemplate
  stepsTemplate := base.stepsTemplate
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
  countTemplate := base.countTemplate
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
def evaluator : CurrentEvaluatorRuntime := {
  toAssocRuntime := {
    toBindingRuntime := {
      toEvalRuntime := base
      assocAddress := 13
      assocBinding := by rfl
      assocClosure := by rfl
      pairlisAddress := 14
      pairlisBinding := by rfl
      pairlisClosure := by rfl
    }
    field := printer.toFieldRuntime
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
def copier : CopyRuntime := {
  inst := base.inst
  funcs := base.funcs
  copyAddress := 15
  tickAddress := 6
  requireAddress := 5
  ensureAddress := 7
  allocAddress := 12
  hitAddress := 3
  countTemplate := base.countTemplate
  fuelTemplate := base.fuelTemplate
  stepsTemplate := base.stepsTemplate
  limitGlobal := {base.heapLimitTemplate with val := .int32 (BitVec.ofNat 32 base.heapLimit)}
  limit := base.heapLimit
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
  limitFits := by decide
  addressBound := by decide
  pageBound := by decide
  pagesFit := by decide
}

def copyProfile : EvaluatorCopyProfile evaluator.toEvaluatorRuntime := {
  runtime := copier
  instanceEq := by rfl
  funcsEq := by rfl
  countEq := by rfl
  fuelEq := by rfl
  stepsEq := by rfl
  limitEq := by rfl
  limitGlobalEq := by rfl
}

theorem printer_bindings : EvaluatorPrintBindings evaluator.toEvaluatorRuntime printer :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem read_runtime : evaluator.toReadRuntime = base.toReadRuntime := rfl

/-- Both evaluator-specific globals are read from the actual initialized store. -/
theorem evaluator_state : EvaluatorState evaluator.toEvaluatorRuntime
    0 1000000 478 0 0 0 0 0 InitializedStore.store InitialData.memory := by
  refine ⟨InitialBuiltins.initial_reader.1,?_,?_⟩
  · rw [InitializedStore.frame.2.2]; rfl
  · rw [InitializedStore.frame.2.2]; rfl

/-- The same initialized state supplies the full mutually recursive printer state. -/
theorem printer_state : ListRuntimeState printer 0 1000000 0
    InitializedStore.store InitialData.memory := evaluator_state.toPrinter printer_bindings

/-- Collector16 is allocated with the exact verified body and six locals. -/
theorem collector_binding : copier.inst.funcs[16]? = some 16 ∧
    copier.funcs[16]? = some (.funcNative copier.inst (.tf [.i32,.i32] [.i32])
      [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body) := by
  exact ⟨rfl,rfl⟩

/-- The concrete source memory and atomic domain accompany the full evaluator state.
Every-node source metadata/certificates and native36/browser warm-up remain open. -/
theorem initial_representation (world : X86.BiosWorld) :
    EvaluatorState evaluator.toEvaluatorRuntime 0 1000000 478 0 0 0 0 0
      InitializedStore.store InitialData.memory ∧
    EvalMemory (InitialSource.state world) InitialData.memory ∧
    ReaderAtomicBelow (InitialSource.reader world) :=
  ⟨evaluator_state,InitialSource.eval_memory world,InitialSource.reader_atomic_below world⟩

end SectorLisp.WasmBridge.InitialProfiles

#print axioms SectorLisp.WasmBridge.InitialProfiles.printer
#print axioms SectorLisp.WasmBridge.InitialProfiles.evaluator
#print axioms SectorLisp.WasmBridge.InitialProfiles.copier
#print axioms SectorLisp.WasmBridge.InitialProfiles.copyProfile
#print axioms SectorLisp.WasmBridge.InitialProfiles.printer_bindings
#print axioms SectorLisp.WasmBridge.InitialProfiles.read_runtime
#print axioms SectorLisp.WasmBridge.InitialProfiles.evaluator_state
#print axioms SectorLisp.WasmBridge.InitialProfiles.printer_state
#print axioms SectorLisp.WasmBridge.InitialProfiles.collector_binding
#print axioms SectorLisp.WasmBridge.InitialProfiles.initial_representation
