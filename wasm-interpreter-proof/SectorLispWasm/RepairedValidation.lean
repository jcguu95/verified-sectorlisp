import SectorLispWasm.RepairedImage
import Wasm.ModuleValidation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SectorLisp.WasmBridge.RepairedInitialization
open Wasm
abbrev module := RepairedImage.module
def validated : Except ValidationError ModuleType := validateModule module
def moduleType : ModuleType := match validated with | .ok mt => mt | .error _ => ⟨[],[]⟩
/-- Kernel validation of the explicit full AST. Exact binary decoding is proved separately. -/
theorem validation_success : validated.isOk=true := by decide_cbv
theorem module_validated : validateModule module=.ok moduleType := by
  change validated=.ok moduleType
  unfold moduleType
  cases h : validated with
  | error e =>
    have success:=validation_success
    rw [h] at success
    change false=true at success
    cases success
  | ok mt => rfl
theorem module_typed : ModuleTyping module moduleType.imports moduleType.exports :=
  (validateModule_iff module moduleType).mp module_validated
end SectorLisp.WasmBridge.RepairedInitialization
#print axioms SectorLisp.WasmBridge.RepairedInitialization.validation_success
#print axioms SectorLisp.WasmBridge.RepairedInitialization.module_validated
#print axioms SectorLisp.WasmBridge.RepairedInitialization.module_typed
