import SectorLispWasm.RepairedImports
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000
namespace SectorLisp.WasmBridge.RepairedInitialization
open Wasm
/-- Foundation allocation for the whole module and canonical typed imports. -/
def allocation := interpAllocModule hostStore module imports globalValues
def allocated : StoreRecord := allocation.1
def inst : Instance := allocation.2.1
def exports : List ModuleExport := allocation.2.2
/-- The executable allocation supplies the declarative allocation equation. -/
theorem allocation_correct : allocModule hostStore module imports globalValues
    (allocated,inst,exports)=true := by decide_cbv
/-- Actual first-page bounds include the empty segment at65536. -/
theorem data_bounds : checkBoundsData inst allocated module dataOffsets=true := by decide_cbv
theorem element_bounds : checkBoundsElem inst allocated module []=true := by
  simp [checkBoundsElem,module_no_start_elements.2]
theorem no_start : checkStart module inst none=true := by decide_cbv
/-- There EXISTS a foundation-instantiated whole module, with concrete host,
allocation, evaluated initializers, bounds and data memory writes. Browser warm-up and complete interpreter simulation for this repaired module
remain separate obligations. -/
theorem module_instantiates : ∃ sEnd : StoreRecord,
    Instantiate hostStore module imports ((sEnd,inst,exports),none) := by
  obtain ⟨sEnd,writes⟩:=initMems_exists_of_bounds data_bounds
  refine ⟨sEnd,moduleType.imports,moduleType.exports,allocated,globalValues,[],dataOffsets,
    module_typed,imports_typed,allocation_correct,globals_evaluate inst allocated,
    elements_evaluate inst allocated,data_evaluate inst allocated,
    element_bounds,data_bounds,no_start,?_⟩
  simpa [initTabs,module_no_start_elements.2] using writes
end SectorLisp.WasmBridge.RepairedInitialization

#print axioms SectorLisp.WasmBridge.RepairedInitialization.allocation_correct
#print axioms SectorLisp.WasmBridge.RepairedInitialization.data_bounds
#print axioms SectorLisp.WasmBridge.RepairedInitialization.element_bounds
#print axioms SectorLisp.WasmBridge.RepairedInitialization.no_start
#print axioms SectorLisp.WasmBridge.RepairedInitialization.module_instantiates
