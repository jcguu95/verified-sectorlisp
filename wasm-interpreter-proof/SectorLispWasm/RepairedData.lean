import SectorLispWasm.RepairedDecodedModule
import SectorLispWasm.InitialData

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SectorLisp.WasmBridge.RepairedData
open Wasm RepairedInitialization

/-- The repaired module retains all three original data declarations. -/
theorem declarations : module.data=[InitialData.first,InitialData.table,InitialData.empty] := by rfl
/-- Function repair leaves the actual allocated sparse memory unchanged. -/
theorem allocated_memory : allocated.mems=[InitialData.fresh] := by rfl

theorem first_write : initMem allocated inst 0 InitialData.first=
    .ok {allocated with mems:=[InitialData.withNames]} := by
  apply initMem_ok_iff.mpr
  refine ⟨0,InitialData.fresh,?_,?_,?_,?_⟩
  · rfl
  · rw [allocated_memory]; rfl
  · rw [InitialData.fresh_length]; change 0+478≤65536; decide
  · rw [allocated_memory]; rfl

theorem table_write : initMem {allocated with mems:=[InitialData.withNames]} inst 32768 InitialData.table=
    .ok {allocated with mems:=[InitialData.memory]} := by
  apply initMem_ok_iff.mpr
  refine ⟨0,InitialData.withNames,?_,rfl,?_,rfl⟩
  · rfl
  · rw [InitialData.names_length]; change 32768+48≤65536; decide

theorem empty_write : initMem {allocated with mems:=[InitialData.memory]} inst 65536 InitialData.empty=
    .ok {allocated with mems:=[InitialData.memory]} := by
  apply initMem_ok_iff.mpr
  refine ⟨0,InitialData.memory,?_,rfl,?_,?_⟩
  · rfl
  · rw [InitialData.memory_length]; change 65536+0≤65536; decide
  · change ({allocated with mems := [InitialData.memory]} : StoreRecord) =
      {allocated with mems := [{InitialData.memory with data := InitialData.memory.data.splice 65536 []}]}
    rw [InitialData.splice_empty]

/-- A concrete repaired store with the same names/table memory, repaired native
closures, and its own instance; no initialization success is assumed. -/
def store : StoreRecord := {allocated with mems:=[InitialData.memory]}

theorem initializes : initMems allocated inst (dataOffsets.map AddressOperand.unsigned) module.data=.ok store := by
  rw [declarations]
  change initMems allocated inst [0,32768,65536] [InitialData.first,InitialData.table,InitialData.empty]=_
  simp only [initMems.eq_def,first_write,table_write,empty_write,store]

theorem instantiates : Instantiate hostStore module imports ((store,inst,exports),none) := by
  refine ⟨moduleType.imports,moduleType.exports,allocated,globalValues,[],dataOffsets,
    module_typed,imports_typed,allocation_correct,globals_evaluate inst allocated,
    elements_evaluate inst allocated,data_evaluate inst allocated,
    element_bounds,data_bounds,no_start,?_⟩
  simpa [initTabs,module_no_start_elements.2] using initializes

theorem memory_lookup : store.mems[0]?=some InitialData.memory := by rfl

theorem frame : store.funcs=allocated.funcs ∧ store.tables=allocated.tables ∧ store.globals=allocated.globals := by
  exact ⟨rfl,rfl,rfl⟩

/-- Whole decoding, actual validation and deterministic three-segment data writes
are connected for the CURRENT browser binary. Runtime simulation is separate. -/
theorem shipped_instantiates :
    Decoder.decode RepairedImage.bytes=.ok module ∧
    validateModule module=.ok moduleType ∧
    Instantiate hostStore module imports ((store,inst,exports),none) :=
  ⟨RepairedWholeModule.decoded,module_validated,instantiates⟩
end SectorLisp.WasmBridge.RepairedData
#print axioms SectorLisp.WasmBridge.RepairedData.declarations
#print axioms SectorLisp.WasmBridge.RepairedData.allocated_memory
#print axioms SectorLisp.WasmBridge.RepairedData.first_write
#print axioms SectorLisp.WasmBridge.RepairedData.table_write
#print axioms SectorLisp.WasmBridge.RepairedData.empty_write
#print axioms SectorLisp.WasmBridge.RepairedData.initializes
#print axioms SectorLisp.WasmBridge.RepairedData.instantiates
#print axioms SectorLisp.WasmBridge.RepairedData.memory_lookup
#print axioms SectorLisp.WasmBridge.RepairedData.frame
#print axioms SectorLisp.WasmBridge.RepairedData.shipped_instantiates
