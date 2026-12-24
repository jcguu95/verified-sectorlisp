import SectorLispWasm.ScalarDecoder
import SectorLispWasm.ModuleFields
import SectorLispWasm.ModuleCursor
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000
namespace SectorLisp.WasmBridge.GlobalSections
open Wasm Wasm.Binary
attribute [local cbv_eval] ScalarDecoder.leaf_const ModuleCursor.bytes_list
private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y=>match x,y with
  | .ok a,.ok b=>if h:a=b then .isTrue (congrArg Except.ok h) else .isFalse (fun e=>h (Except.ok.inj e))
  | .error a,.error b=>if h:a=b then .isTrue (congrArg Except.error h) else .isFalse (fun e=>h (Except.error.inj e))
  | .ok _,.error _=>.isFalse (by intro h;cases h)
  | .error _,.ok _=>.isFalse (by intro h;cases h)
/-- Actual COMPLETE section parse in the SAME full module buffer with absolute bounds. -/
theorem types_global : complete (vector Decoder.functionType) (ModuleImage.bytes.toByteSlice 10 58)=.ok ModuleFields.types.toArray := by decide_cbv
/-- Actual COMPLETE section parse in the SAME full module buffer with absolute bounds. -/
theorem imports_global : complete (vector Decoder.importFunction) (ModuleImage.bytes.toByteSlice 60 162)=.ok ModuleFields.imports.toArray := by decide_cbv
/-- Actual COMPLETE section parse in the SAME full module buffer with absolute bounds. -/
theorem functions_global : complete (vector u32) (ModuleImage.bytes.toByteSlice 164 197)=.ok ModuleFields.functionTypes.toArray := by decide_cbv
/-- Actual COMPLETE section parse in the SAME full module buffer with absolute bounds. -/
theorem tables_global : complete (vector Decoder.table) (ModuleImage.bytes.toByteSlice 199 203)=.ok ModuleFields.tables.toArray := by decide_cbv
/-- Actual COMPLETE section parse in the SAME full module buffer with absolute bounds. -/
theorem memories_global : complete (vector memoryType) (ModuleImage.bytes.toByteSlice 205 210)=.ok ModuleFields.mems.toArray := by decide_cbv
/-- Actual COMPLETE section parse in the SAME full module buffer with absolute bounds. -/
theorem globals_global : complete (vector Decoder.global) (ModuleImage.bytes.toByteSlice 212 280)=.ok ModuleFields.globals.toArray := by decide_cbv
/-- Actual COMPLETE section parse in the SAME full module buffer with absolute bounds. -/
theorem exports_global : complete (vector Decoder.readExport) (ModuleImage.bytes.toByteSlice 283 437)=.ok ModuleFields.exports.toArray := by decide_cbv
/-- Actual COMPLETE section parse in the SAME full module buffer with absolute bounds. -/
theorem data_global : complete (vector Decoder.dataSegment) (ModuleImage.bytes.toByteSlice 2700 3247)=.ok ModuleFields.data.toArray := by decide_cbv
end SectorLisp.WasmBridge.GlobalSections
#print axioms SectorLisp.WasmBridge.GlobalSections.types_global
#print axioms SectorLisp.WasmBridge.GlobalSections.imports_global
#print axioms SectorLisp.WasmBridge.GlobalSections.functions_global
#print axioms SectorLisp.WasmBridge.GlobalSections.tables_global
#print axioms SectorLisp.WasmBridge.GlobalSections.memories_global
#print axioms SectorLisp.WasmBridge.GlobalSections.globals_global
#print axioms SectorLisp.WasmBridge.GlobalSections.exports_global
#print axioms SectorLisp.WasmBridge.GlobalSections.data_global
