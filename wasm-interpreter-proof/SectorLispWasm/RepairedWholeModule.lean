import SectorLispWasm.RepairedImage
import SectorLispWasm.RepairedSectionFold
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000
namespace SectorLisp.WasmBridge.RepairedWholeModule
open Wasm Wasm.Binary RepairedRawCodeWindows
attribute [local cbv_opaque] RepairedRawCodeWindows.window Decoder.readSection name RepairedImage.codes
attribute [local cbv_opaque] ModuleFields.types ModuleFields.imports ModuleFields.functionTypes ModuleFields.tables ModuleFields.mems ModuleFields.globals ModuleFields.exports ModuleFields.data
attribute [local cbv_eval] RepairedCodeCursor.byte_window RepairedCodeCursor.take_window RepairedCodeCursor.start RepairedCodeCursor.stop RepairedCodeCursor.size
attribute [local cbv_eval] RepairedSectionFold.types_read RepairedSectionFold.imports_read RepairedSectionFold.functions_read RepairedSectionFold.tables_read RepairedSectionFold.memories_read RepairedSectionFold.globals_read RepairedSectionFold.exports_read RepairedSectionFold.code_read RepairedSectionFold.data_read RepairedSectionFold.custom_read
/-- All sections have been consumed; functions are paired separately by decode. -/
def accumulator : Decoder.Acc := {
 module := {types:=ModuleFields.types,funcs:=[],tables:=ModuleFields.tables,mems:=ModuleFields.mems,globals:=ModuleFields.globals,elem:=[],start:=none,data:=ModuleFields.data,imports:=ModuleFields.imports,exports:=ModuleFields.exports},
 functionTypes:=ModuleFields.functionTypes,code:=RepairedImage.codes}
/-- Actual header, ordering, envelopes, callbacks and custom section consume
all 4603 shipped bytes. No successful whole-module parse is assumed. -/
theorem reader_decoded : complete (FoldReader.reader ({} : Decoder.Acc) Decoder.readSection) (window 0 4603)=.ok accumulator := by cbv
/-- Foundation foldSections consumes the exact flat binary. -/
theorem folded : foldSections RepairedImage.bytes ({} : Decoder.Acc) Decoder.readSection=.ok accumulator := by
  rw [FoldReader.fold_reader]
  change complete (FoldReader.reader ({} : Decoder.Acc) Decoder.readSection) (window 0 RepairedImage.bytes.size)=.ok accumulator
  rw [RepairedCodeCursor.buffer_size]
  exact reader_decoded
/-- Exact type/code lengths agree; this is not an assumed decoder guard. -/
theorem counts : accumulator.functionTypes.length=32 ∧ accumulator.code.length=32 := by constructor <;> rfl
/-- Pairing the decoded types and bodies yields the full candidate module. -/
theorem paired : {accumulator.module with funcs:=List.zipWith (fun t c=> (⟨.typeidx t,c.locals,c.expr⟩ : ModuleFunc)) accumulator.functionTypes accumulator.code}=RepairedImage.module := by
  change {accumulator.module with funcs:=List.zipWith (fun t c=> (⟨.typeidx t,c.locals,c.expr⟩ : ModuleFunc)) ModuleFields.functionTypes RepairedImage.codes}=RepairedImage.module
  rw [RepairedImage.module_functions]
  rfl
/-- Complete actual decoder success of ALL 4603 bytes, not isolated sections. -/
theorem decoded : Decoder.decode RepairedImage.bytes=.ok RepairedImage.module := by
  unfold Decoder.decode
  rw [folded]
  change Except.ok {accumulator.module with funcs:=List.zipWith (fun t c=> (⟨.typeidx t,c.locals,c.expr⟩ : ModuleFunc)) accumulator.functionTypes accumulator.code}=Except.ok RepairedImage.module
  rw [paired]
end SectorLisp.WasmBridge.RepairedWholeModule
#print axioms SectorLisp.WasmBridge.RepairedWholeModule.reader_decoded
#print axioms SectorLisp.WasmBridge.RepairedWholeModule.folded
#print axioms SectorLisp.WasmBridge.RepairedWholeModule.counts
#print axioms SectorLisp.WasmBridge.RepairedWholeModule.paired
#print axioms SectorLisp.WasmBridge.RepairedWholeModule.decoded
