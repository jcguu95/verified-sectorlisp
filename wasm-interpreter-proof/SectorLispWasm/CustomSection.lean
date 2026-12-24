import SectorLispWasm.ModuleFields
import SectorLispWasm.ModuleCursor
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000
namespace SectorLisp.WasmBridge.CustomSection
open Wasm Wasm.Binary
attribute [local cbv_eval] ModuleCursor.bytes_list
private instance : DecidableEq ByteSlice := fun a b=>
  decidable_of_iff (ParserWindows.key a=ParserWindows.key b) (ParserWindows.eq_iff_key a b).symm
private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y=>match x,y with
  | .ok a,.ok b=>if h:a=b then .isTrue (congrArg Except.ok h) else .isFalse (fun e=>h (Except.ok.inj e))
  | .error a,.error b=>if h:a=b then .isTrue (congrArg Except.error h) else .isFalse (fun e=>h (Except.error.inj e))
  | .ok _,.error _=>.isFalse (by intro h;cases h)
  | .error _,.ok _=>.isFalse (by intro h;cases h)
/-- Custom section name parsing retains its debug-data suffix, as foldSections requires.
This deliberately is NOT complete name parsing of the1354-byte payload. -/
theorem name_read : name (ModuleImage.bytes.toByteSlice 3250 4604)=.ok ("name",ModuleImage.bytes.toByteSlice 3255 4604) := by decide_cbv
end SectorLisp.WasmBridge.CustomSection
#print axioms SectorLisp.WasmBridge.CustomSection.name_read
