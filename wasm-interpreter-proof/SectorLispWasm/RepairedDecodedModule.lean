import SectorLispWasm.RepairedWholeModule
import SectorLispWasm.RepairedAllocation
namespace SectorLisp.WasmBridge.RepairedDecodedModule
open Wasm RepairedInitialization
/-- Validation now applies to the ACTUALLY decoded shipped binary. -/
theorem validated : ∃ m : Module, Decoder.decode RepairedImage.bytes=.ok m ∧ validateModule m=.ok moduleType :=
  ⟨RepairedImage.module,RepairedWholeModule.decoded,module_validated⟩
/-- Declarative module typing of that same decoded AST. -/
theorem typed : ∃ m : Module, Decoder.decode RepairedImage.bytes=.ok m ∧ ModuleTyping m moduleType.imports moduleType.exports :=
  ⟨RepairedImage.module,RepairedWholeModule.decoded,module_typed⟩
/-- The decoded whole binary instantiates with the concrete canonical imports,
initializer evaluations, bounds and initial data writes already proved.
This does not establish the separate browser warm-up or interpreter profile. -/
theorem instantiates : ∃ (m : Module) (sEnd : StoreRecord),
    Decoder.decode RepairedImage.bytes=.ok m ∧
    validateModule m=.ok moduleType ∧
    ModuleTyping m moduleType.imports moduleType.exports ∧
    Instantiate hostStore m imports ((sEnd,inst,exports),none) := by
  obtain ⟨sEnd,h⟩:=module_instantiates
  exact ⟨RepairedImage.module,sEnd,RepairedWholeModule.decoded,module_validated,module_typed,h⟩
end SectorLisp.WasmBridge.RepairedDecodedModule
#print axioms SectorLisp.WasmBridge.RepairedDecodedModule.validated
#print axioms SectorLisp.WasmBridge.RepairedDecodedModule.typed
#print axioms SectorLisp.WasmBridge.RepairedDecodedModule.instantiates
