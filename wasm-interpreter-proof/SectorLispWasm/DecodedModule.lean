import SectorLispWasm.WholeModule
import SectorLispWasm.ModuleAllocation
namespace SectorLisp.WasmBridge.DecodedModule
open Wasm ModuleInitialization
/-- Validation now applies to the ACTUALLY decoded shipped binary. -/
theorem validated : ∃ m : Module, Decoder.decode EvconRepairBinary.bytes=.ok m ∧ validateModule m=.ok moduleType :=
  ⟨ModuleImage.module,WholeModule.shipped_decoded,module_validated⟩
/-- Declarative module typing of that same decoded AST. -/
theorem typed : ∃ m : Module, Decoder.decode EvconRepairBinary.bytes=.ok m ∧ ModuleTyping m moduleType.imports moduleType.exports :=
  ⟨ModuleImage.module,WholeModule.shipped_decoded,module_typed⟩
/-- The decoded whole binary instantiates with the concrete canonical imports,
initializer evaluations, bounds and initial data writes already proved.
This does not establish the separate browser warm-up or interpreter profile. -/
theorem instantiates : ∃ (m : Module) (sEnd : StoreRecord),
    Decoder.decode EvconRepairBinary.bytes=.ok m ∧
    validateModule m=.ok moduleType ∧
    ModuleTyping m moduleType.imports moduleType.exports ∧
    Instantiate hostStore m imports ((sEnd,inst,exports),none) := by
  obtain ⟨sEnd,h⟩:=module_instantiates
  exact ⟨ModuleImage.module,sEnd,WholeModule.shipped_decoded,module_validated,module_typed,h⟩
end SectorLisp.WasmBridge.DecodedModule
#print axioms SectorLisp.WasmBridge.DecodedModule.validated
#print axioms SectorLisp.WasmBridge.DecodedModule.typed
#print axioms SectorLisp.WasmBridge.DecodedModule.instantiates
