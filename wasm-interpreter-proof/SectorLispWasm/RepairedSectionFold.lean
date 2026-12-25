import SectorLispWasm.RepairedImage
import SectorLispWasm.RepairedCodeVector
import SectorLispWasm.RepairedGlobalSections
import SectorLispWasm.ParserComposition
import SectorLispWasm.RepairedCustomSection
import SectorLispWasm.FoldReader
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000
namespace SectorLisp.WasmBridge.RepairedSectionFold
open Wasm Wasm.Binary RepairedRawCodeWindows
/-- Actual section callback for every accumulator at this original-buffer payload. -/
theorem types_read (a : Decoder.Acc) : complete (Decoder.readSection a .types) (window 10 58)=.ok {a with module:={a.module with types:=ModuleFields.types}} := by
  simpa using ParserComposition.section_types a ModuleFields.types.toArray (window 10 58) RepairedGlobalSections.types_global
/-- Actual section callback for every accumulator at this original-buffer payload. -/
theorem imports_read (a : Decoder.Acc) : complete (Decoder.readSection a .imports) (window 60 162)=.ok {a with module:={a.module with imports:=ModuleFields.imports}} := by
  simpa using ParserComposition.section_imports a ModuleFields.imports.toArray (window 60 162) RepairedGlobalSections.imports_global
/-- Actual section callback for every accumulator at this original-buffer payload. -/
theorem functions_read (a : Decoder.Acc) : complete (Decoder.readSection a .functions) (window 164 197)=.ok {a with functionTypes:=ModuleFields.functionTypes} := by
  simpa using ParserComposition.section_functions a ModuleFields.functionTypes.toArray (window 164 197) RepairedGlobalSections.functions_global
/-- Actual section callback for every accumulator at this original-buffer payload. -/
theorem tables_read (a : Decoder.Acc) : complete (Decoder.readSection a .tables) (window 199 203)=.ok {a with module:={a.module with tables:=ModuleFields.tables}} := by
  simpa using ParserComposition.section_tables a ModuleFields.tables.toArray (window 199 203) RepairedGlobalSections.tables_global
/-- Actual section callback for every accumulator at this original-buffer payload. -/
theorem memories_read (a : Decoder.Acc) : complete (Decoder.readSection a .memories) (window 205 210)=.ok {a with module:={a.module with mems:=ModuleFields.mems}} := by
  simpa using ParserComposition.section_memories a ModuleFields.mems.toArray (window 205 210) RepairedGlobalSections.memories_global
/-- Actual section callback for every accumulator at this original-buffer payload. -/
theorem globals_read (a : Decoder.Acc) : complete (Decoder.readSection a .globals) (window 212 280)=.ok {a with module:={a.module with globals:=ModuleFields.globals}} := by
  simpa using ParserComposition.section_globals a ModuleFields.globals.toArray (window 212 280) RepairedGlobalSections.globals_global
/-- Actual section callback for every accumulator at this original-buffer payload. -/
theorem exports_read (a : Decoder.Acc) : complete (Decoder.readSection a .exports) (window 283 437)=.ok {a with module:={a.module with exports:=ModuleFields.exports}} := by
  simpa using ParserComposition.section_exports a ModuleFields.exports.toArray (window 283 437) RepairedGlobalSections.exports_global
/-- Actual section callback for every accumulator at this original-buffer payload. -/
theorem code_read (a : Decoder.Acc) : complete (Decoder.readSection a .code) (window 440 2696)=.ok {a with code:=RepairedImage.codes} := by
  simpa using ParserComposition.section_code a RepairedImage.codes.toArray (window 440 2696) RepairedCodeVector.decoded
/-- Actual section callback for every accumulator at this original-buffer payload. -/
theorem data_read (a : Decoder.Acc) : complete (Decoder.readSection a .data) (window 2699 3246)=.ok {a with module:={a.module with data:=ModuleFields.data}} := by
  simpa using ParserComposition.section_data a ModuleFields.data.toArray (window 2699 3246) RepairedGlobalSections.data_global
/-- The custom name reader preserves the permitted debug suffix. -/
theorem custom_read : name (window 3249 4603)=.ok ("name",window 3254 4603) := RepairedCustomSection.name_read
end SectorLisp.WasmBridge.RepairedSectionFold
#print axioms SectorLisp.WasmBridge.RepairedSectionFold.types_read
#print axioms SectorLisp.WasmBridge.RepairedSectionFold.imports_read
#print axioms SectorLisp.WasmBridge.RepairedSectionFold.functions_read
#print axioms SectorLisp.WasmBridge.RepairedSectionFold.tables_read
#print axioms SectorLisp.WasmBridge.RepairedSectionFold.memories_read
#print axioms SectorLisp.WasmBridge.RepairedSectionFold.globals_read
#print axioms SectorLisp.WasmBridge.RepairedSectionFold.exports_read
#print axioms SectorLisp.WasmBridge.RepairedSectionFold.code_read
#print axioms SectorLisp.WasmBridge.RepairedSectionFold.data_read
#print axioms SectorLisp.WasmBridge.RepairedSectionFold.custom_read
