import SectorLispWasm.CodeVector
import SectorLispWasm.GlobalSections
import SectorLispWasm.ParserComposition
import SectorLispWasm.CustomSection
import SectorLispWasm.FoldReader
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000
namespace SectorLisp.WasmBridge.SectionFold
open Wasm Wasm.Binary RawCodeWindows
/-- Actual section callback for every accumulator at this original-buffer payload. -/
theorem types_read (a : Decoder.Acc) : complete (Decoder.readSection a .types) (window 10 58)=.ok {a with module:={a.module with types:=ModuleFields.types}} := by
  simpa using ParserComposition.section_types a ModuleFields.types.toArray (window 10 58) GlobalSections.types_global
/-- Actual section callback for every accumulator at this original-buffer payload. -/
theorem imports_read (a : Decoder.Acc) : complete (Decoder.readSection a .imports) (window 60 162)=.ok {a with module:={a.module with imports:=ModuleFields.imports}} := by
  simpa using ParserComposition.section_imports a ModuleFields.imports.toArray (window 60 162) GlobalSections.imports_global
/-- Actual section callback for every accumulator at this original-buffer payload. -/
theorem functions_read (a : Decoder.Acc) : complete (Decoder.readSection a .functions) (window 164 197)=.ok {a with functionTypes:=ModuleFields.functionTypes} := by
  simpa using ParserComposition.section_functions a ModuleFields.functionTypes.toArray (window 164 197) GlobalSections.functions_global
/-- Actual section callback for every accumulator at this original-buffer payload. -/
theorem tables_read (a : Decoder.Acc) : complete (Decoder.readSection a .tables) (window 199 203)=.ok {a with module:={a.module with tables:=ModuleFields.tables}} := by
  simpa using ParserComposition.section_tables a ModuleFields.tables.toArray (window 199 203) GlobalSections.tables_global
/-- Actual section callback for every accumulator at this original-buffer payload. -/
theorem memories_read (a : Decoder.Acc) : complete (Decoder.readSection a .memories) (window 205 210)=.ok {a with module:={a.module with mems:=ModuleFields.mems}} := by
  simpa using ParserComposition.section_memories a ModuleFields.mems.toArray (window 205 210) GlobalSections.memories_global
/-- Actual section callback for every accumulator at this original-buffer payload. -/
theorem globals_read (a : Decoder.Acc) : complete (Decoder.readSection a .globals) (window 212 280)=.ok {a with module:={a.module with globals:=ModuleFields.globals}} := by
  simpa using ParserComposition.section_globals a ModuleFields.globals.toArray (window 212 280) GlobalSections.globals_global
/-- Actual section callback for every accumulator at this original-buffer payload. -/
theorem exports_read (a : Decoder.Acc) : complete (Decoder.readSection a .exports) (window 283 437)=.ok {a with module:={a.module with exports:=ModuleFields.exports}} := by
  simpa using ParserComposition.section_exports a ModuleFields.exports.toArray (window 283 437) GlobalSections.exports_global
/-- Actual section callback for every accumulator at this original-buffer payload. -/
theorem code_read (a : Decoder.Acc) : complete (Decoder.readSection a .code) (window 440 2697)=.ok {a with code:=CodeFields.codes} := by
  simpa using ParserComposition.section_code a CodeFields.codes.toArray (window 440 2697) CodeVector.decoded
/-- Actual section callback for every accumulator at this original-buffer payload. -/
theorem data_read (a : Decoder.Acc) : complete (Decoder.readSection a .data) (window 2700 3247)=.ok {a with module:={a.module with data:=ModuleFields.data}} := by
  simpa using ParserComposition.section_data a ModuleFields.data.toArray (window 2700 3247) GlobalSections.data_global
/-- The custom name reader preserves the permitted debug suffix. -/
theorem custom_read : name (window 3250 4604)=.ok ("name",window 3255 4604) := CustomSection.name_read
end SectorLisp.WasmBridge.SectionFold
#print axioms SectorLisp.WasmBridge.SectionFold.types_read
#print axioms SectorLisp.WasmBridge.SectionFold.imports_read
#print axioms SectorLisp.WasmBridge.SectionFold.functions_read
#print axioms SectorLisp.WasmBridge.SectionFold.tables_read
#print axioms SectorLisp.WasmBridge.SectionFold.memories_read
#print axioms SectorLisp.WasmBridge.SectionFold.globals_read
#print axioms SectorLisp.WasmBridge.SectionFold.exports_read
#print axioms SectorLisp.WasmBridge.SectionFold.code_read
#print axioms SectorLisp.WasmBridge.SectionFold.data_read
#print axioms SectorLisp.WasmBridge.SectionFold.custom_read
