import SectorLispWasm.ParserComposition
import SectorLispWasm.ModuleFields
import SectorLispWasm.ByteProvenance
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000
namespace SectorLisp.WasmBridge.SectionPayloads
open Wasm Wasm.Binary
@[local cbv_eval] private theorem leaf_const : Decoder.leaf (65 : UInt8) =
    (do return .const (.int32 (← i32))) := by rfl
private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun x y => match x,y with
  | .ok a,.ok b => if h:a=b then .isTrue (congrArg Except.ok h) else .isFalse (fun e=>h (Except.ok.inj e))
  | .error a,.error b => if h:a=b then .isTrue (congrArg Except.error h) else .isFalse (fun e=>h (Except.error.inj e))
  | .ok _,.error _ => .isFalse (by intro h; cases h)
  | .error _,.ok _ => .isFalse (by intro h; cases h)

/-- Exact isolated types payload, retaining its vector count and all entries. -/
def typesBytes : ByteArray := ⟨#[9,96,1,127,1,127,96,0,1,127,96,1,127,0,96,4,127,127,127,127,0,96,2,127,127,0,96,3,127,127,127,0,96,0,0,96,2,127,127,1,127,96,3,127,127,127,1,127]⟩
/-- Kernel provenance for the SAME current binary, not a separately assumed payload. -/
theorem types_slice : EvconRepairBinary.bytes.extract 10 58=typesBytes := by
  rw [ModuleInitialization.current_bytes]
  rw [ByteArray.ext_iff,ByteArray.data_extract,←Array.toList_inj,Array.toList_extract]
  decide_cbv
/-- Decode the entire types payload into the corresponding candidate fields. -/
private theorem types_view_decoded : complete (vector Decoder.functionType) typesBytes.toByteSlice=.ok ModuleFields.types.toArray := by decide_cbv
/-- The small exact field view is equal to the FULL candidate module projection. -/
theorem types_decoded : complete (vector Decoder.functionType) typesBytes.toByteSlice=.ok ModuleImage.module.types.toArray := by
  rw [ModuleFields.types_eq]
  exact types_view_decoded

/-- Exact isolated imports payload, retaining its vector count and all entries. -/
def importsBytes : ByteArray := ⟨#[5,10,115,101,99,116,111,114,108,105,115,112,8,114,101,97,100,95,107,101,121,0,1,10,115,101,99,116,111,114,108,105,115,112,10,119,114,105,116,101,95,98,121,116,101,0,2,10,115,101,99,116,111,114,108,105,115,112,5,101,118,101,110,116,0,3,10,115,101,99,116,111,114,108,105,115,112,3,104,105,116,0,2,10,115,101,99,116,111,114,108,105,115,112,5,97,98,111,114,116,0,4]⟩
/-- Kernel provenance for the SAME current binary, not a separately assumed payload. -/
theorem imports_slice : EvconRepairBinary.bytes.extract 60 162=importsBytes := by
  rw [ModuleInitialization.current_bytes]
  rw [ByteArray.ext_iff,ByteArray.data_extract,←Array.toList_inj,Array.toList_extract]
  decide_cbv
/-- Decode the entire imports payload into the corresponding candidate fields. -/
private theorem imports_view_decoded : complete (vector Decoder.importFunction) importsBytes.toByteSlice=.ok ModuleFields.imports.toArray := by decide_cbv
/-- The small exact field view is equal to the FULL candidate module projection. -/
theorem imports_decoded : complete (vector Decoder.importFunction) importsBytes.toByteSlice=.ok ModuleImage.module.imports.toArray := by
  rw [ModuleFields.imports_eq]
  exact imports_view_decoded

/-- Exact isolated functions payload, retaining its vector count and all entries. -/
def functionsBytes : ByteArray := ⟨#[32,5,6,2,0,0,0,0,7,7,8,8,7,7,7,8,8,7,7,2,2,1,0,7,0,0,1,1,7,7,7,8,1]⟩
/-- Kernel provenance for the SAME current binary, not a separately assumed payload. -/
theorem functions_slice : EvconRepairBinary.bytes.extract 164 197=functionsBytes := by
  rw [ModuleInitialization.current_bytes]
  rw [ByteArray.ext_iff,ByteArray.data_extract,←Array.toList_inj,Array.toList_extract]
  decide_cbv
/-- Decode the entire functions payload into the corresponding candidate fields. -/
private theorem functions_view_decoded : complete (vector u32) functionsBytes.toByteSlice=.ok ModuleFields.functionTypes.toArray := by decide_cbv
/-- The small exact field view is equal to the FULL candidate module projection. -/
theorem functions_decoded : complete (vector u32) functionsBytes.toByteSlice=.ok (ModuleImage.module.funcs.map (fun f=>match f.type with | .typeidx i=>i)).toArray := by
  rw [ModuleFields.functionTypes_eq]
  exact functions_view_decoded

/-- Exact isolated tables payload, retaining its vector count and all entries. -/
def tablesBytes : ByteArray := ⟨#[1,112,0,0]⟩
/-- Kernel provenance for the SAME current binary, not a separately assumed payload. -/
theorem tables_slice : EvconRepairBinary.bytes.extract 199 203=tablesBytes := by
  rw [ModuleInitialization.current_bytes]
  rw [ByteArray.ext_iff,ByteArray.data_extract,←Array.toList_inj,Array.toList_extract]
  decide_cbv
/-- Decode the entire tables payload into the corresponding candidate fields. -/
private theorem tables_view_decoded : complete (vector Decoder.table) tablesBytes.toByteSlice=.ok ModuleFields.tables.toArray := by decide_cbv
/-- The small exact field view is equal to the FULL candidate module projection. -/
theorem tables_decoded : complete (vector Decoder.table) tablesBytes.toByteSlice=.ok ModuleImage.module.tables.toArray := by
  rw [ModuleFields.tables_eq]
  exact tables_view_decoded

/-- Exact isolated memories payload, retaining its vector count and all entries. -/
def memoriesBytes : ByteArray := ⟨#[1,1,1,128,16]⟩
/-- Kernel provenance for the SAME current binary, not a separately assumed payload. -/
theorem memories_slice : EvconRepairBinary.bytes.extract 205 210=memoriesBytes := by
  rw [ModuleInitialization.current_bytes]
  rw [ByteArray.ext_iff,ByteArray.data_extract,←Array.toList_inj,Array.toList_extract]
  decide_cbv
/-- Decode the entire memories payload into the corresponding candidate fields. -/
private theorem memories_view_decoded : complete (vector memoryType) memoriesBytes.toByteSlice=.ok ModuleFields.mems.toArray := by decide_cbv
/-- The small exact field view is equal to the FULL candidate module projection. -/
theorem memories_decoded : complete (vector memoryType) memoriesBytes.toByteSlice=.ok ModuleImage.module.mems.toArray := by
  rw [ModuleFields.mems_eq]
  exact memories_view_decoded

/-- Exact isolated globals payload, retaining its vector count and all entries. -/
def globalsBytes : ByteArray := ⟨#[12,127,0,65,0,11,127,1,65,0,11,127,1,65,222,3,11,127,1,65,192,132,61,11,127,1,65,0,11,127,1,65,192,132,61,11,127,1,65,128,128,2,11,127,1,65,0,11,127,1,65,0,11,127,1,65,0,11,127,1,65,0,11,127,1,65,0,11]⟩
/-- Kernel provenance for the SAME current binary, not a separately assumed payload. -/
theorem globals_slice : EvconRepairBinary.bytes.extract 212 280=globalsBytes := by
  rw [ModuleInitialization.current_bytes]
  rw [ByteArray.ext_iff,ByteArray.data_extract,←Array.toList_inj,Array.toList_extract]
  decide_cbv
/-- Decode the entire globals payload into the corresponding candidate fields. -/
private theorem globals_view_decoded : complete (vector Decoder.global) globalsBytes.toByteSlice=.ok ModuleFields.globals.toArray := by decide_cbv
/-- The small exact field view is equal to the FULL candidate module projection. -/
theorem globals_decoded : complete (vector Decoder.global) globalsBytes.toByteSlice=.ok ModuleImage.module.globals.toArray := by
  rw [ModuleFields.globals_eq]
  exact globals_view_decoded

/-- Exact isolated exports payload, retaining its vector count and all entries. -/
def exportsBytes : ByteArray := ⟨#[15,6,109,101,109,111,114,121,2,0,10,104,101,97,112,95,99,111,117,110,116,3,1,6,102,105,110,105,115,104,3,2,4,102,117,101,108,3,3,5,115,116,101,112,115,3,4,10,104,101,97,112,95,108,105,109,105,116,3,5,10,97,116,111,109,95,108,105,109,105,116,3,6,5,99,97,99,104,101,3,7,7,112,101,110,100,105,110,103,3,8,7,115,99,114,97,116,99,104,3,9,11,115,116,97,116,105,99,95,104,105,116,115,3,10,12,100,121,110,97,109,105,99,95,104,105,116,115,3,11,3,114,117,110,0,36,4,114,101,97,100,0,31,8,101,118,97,108,117,97,116,101,0,22]⟩
/-- Kernel provenance for the SAME current binary, not a separately assumed payload. -/
theorem exports_slice : EvconRepairBinary.bytes.extract 283 437=exportsBytes := by
  rw [ModuleInitialization.current_bytes]
  rw [ByteArray.ext_iff,ByteArray.data_extract,←Array.toList_inj,Array.toList_extract]
  decide_cbv
/-- Decode the entire exports payload into the corresponding candidate fields. -/
private theorem exports_view_decoded : complete (vector Decoder.readExport) exportsBytes.toByteSlice=.ok ModuleFields.exports.toArray := by decide_cbv
/-- The small exact field view is equal to the FULL candidate module projection. -/
theorem exports_decoded : complete (vector Decoder.readExport) exportsBytes.toByteSlice=.ok ModuleImage.module.exports.toArray := by
  rw [ModuleFields.exports_eq]
  exact exports_view_decoded

/-- Exact isolated data payload, retaining its vector count and all entries. -/
def dataBytes : ByteArray := ⟨#[3,0,65,0,11,222,3,78,73,76,0,84,0,234,55,0,192,7,0,81,85,79,84,69,0,67,79,78,68,0,82,69,65,68,0,80,82,73,78,84,0,67,65,82,0,67,68,82,0,67,79,78,83,0,69,81,0,65,84,79,77,0,188,0,128,14,31,14,7,14,23,187,2,0,137,225,176,13,232,75,0,232,105,0,232,73,1,150,232,86,0,235,237,137,207,136,208,60,32,118,2,170,150,49,192,205,22,137,197,232,44,0,60,32,118,235,60,41,118,5,128,250,41,119,226,136,61,150,195,176,40,255,48,139,52,232,36,0,176,32,94,133,246,120,242,116,5,176,249,232,22,0,176,46,52,7,180,14,205,16,60,13,116,246,146,195,135,254,133,255,117,5,176,13,232,235,255,133,246,120,204,172,132,192,117,244,195,137,234,232,157,255,60,40,116,99,81,137,253,41,205,69,49,255,94,86,137,233,137,248,56,61,116,12,243,166,116,10,79,49,192,174,117,253,235,234,243,164,89,195,133,255,116,22,255,49,139,5,232,175,0,95,80,232,240,255,95,135,249,137,13,137,1,141,77,4,151,195,61,50,0,119,73,139,60,116,107,60,28,116,151,60,23,116,168,60,34,116,113,60,42,114,108,139,48,173,116,215,49,248,117,86,176,4,195,232,51,255,60,41,116,76,232,143,255,80,232,242,255,235,191,57,215,114,197,255,49,139,61,232,245,255,95,80,232,240,255,95,232,172,255,41,240,1,208,195,86,232,41,0,94,133,192,121,169,151,139,57,87,139,61,133,255,116,56,173,255,49,139,61,139,52,232,138,255,151,146,232,133,255,146,95,235,233,133,255,121,170,49,192,195,137,214,139,60,139,48,175,117,249,60,175,139,5,195,139,57,87,139,53,173,232,12,0,95,133,192,116,242,255,53,95,139,57,139,5,133,192,116,55,121,215,150,173,61,12,0,139,60,116,217,61,18,0,116,217,82,81,80,232,44,255,150,88,232,150,255,144,144,144,144,144,144,0,210,90,137,206,151,232,105,255,137,215,0,210,41,241,60,0,243,164,137,249,90,195,206,0,76,65,77,66,68,65,0,0,65,128,128,2,11,48,0,0,0,0,4,0,0,0,12,0,0,0,18,0,0,0,23,0,0,0,28,0,0,0,34,0,0,0,38,0,0,0,42,0,0,0,47,0,0,0,50,0,0,0,215,1,0,0,0,65,128,128,4,11,0]⟩
/-- Kernel provenance for the SAME current binary, not a separately assumed payload. -/
theorem data_slice : EvconRepairBinary.bytes.extract 2700 3247=dataBytes := by
  rw [ModuleInitialization.current_bytes]
  rw [ByteArray.ext_iff,ByteArray.data_extract,←Array.toList_inj,Array.toList_extract]
  decide_cbv
/-- Decode the entire data payload into the corresponding candidate fields. -/
private theorem data_view_decoded : complete (vector Decoder.dataSegment) dataBytes.toByteSlice=.ok ModuleFields.data.toArray := by decide_cbv
/-- The small exact field view is equal to the FULL candidate module projection. -/
theorem data_decoded : complete (vector Decoder.dataSegment) dataBytes.toByteSlice=.ok ModuleImage.module.data.toArray := by
  rw [ModuleFields.data_eq]
  exact data_view_decoded
end SectorLisp.WasmBridge.SectionPayloads

#print axioms SectorLisp.WasmBridge.SectionPayloads.types_slice
#print axioms SectorLisp.WasmBridge.SectionPayloads.types_decoded
#print axioms SectorLisp.WasmBridge.SectionPayloads.imports_slice
#print axioms SectorLisp.WasmBridge.SectionPayloads.imports_decoded
#print axioms SectorLisp.WasmBridge.SectionPayloads.functions_slice
#print axioms SectorLisp.WasmBridge.SectionPayloads.functions_decoded
#print axioms SectorLisp.WasmBridge.SectionPayloads.tables_slice
#print axioms SectorLisp.WasmBridge.SectionPayloads.tables_decoded
#print axioms SectorLisp.WasmBridge.SectionPayloads.memories_slice
#print axioms SectorLisp.WasmBridge.SectionPayloads.memories_decoded
#print axioms SectorLisp.WasmBridge.SectionPayloads.globals_slice
#print axioms SectorLisp.WasmBridge.SectionPayloads.globals_decoded
#print axioms SectorLisp.WasmBridge.SectionPayloads.exports_slice
#print axioms SectorLisp.WasmBridge.SectionPayloads.exports_decoded
#print axioms SectorLisp.WasmBridge.SectionPayloads.data_slice
#print axioms SectorLisp.WasmBridge.SectionPayloads.data_decoded
