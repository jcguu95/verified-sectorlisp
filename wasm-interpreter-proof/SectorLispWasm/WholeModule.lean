import SectorLispWasm.SectionFold
import SectorLispWasm.ByteProvenance
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 5000000
namespace SectorLisp.WasmBridge.WholeModule
open Wasm Wasm.Binary RawCodeWindows
attribute [local cbv_opaque] RawCodeWindows.window Decoder.readSection name CodeFields.codes
attribute [local cbv_opaque] ModuleFields.types ModuleFields.imports ModuleFields.functionTypes ModuleFields.tables ModuleFields.mems ModuleFields.globals ModuleFields.exports ModuleFields.data
attribute [local cbv_eval] CodeCursor.byte_window CodeCursor.take_window CodeCursor.start CodeCursor.stop CodeCursor.size
attribute [local cbv_eval] SectionFold.types_read SectionFold.imports_read SectionFold.functions_read SectionFold.tables_read SectionFold.memories_read SectionFold.globals_read SectionFold.exports_read SectionFold.code_read SectionFold.data_read SectionFold.custom_read
/-- All sections have been consumed; functions are paired separately by decode. -/
def accumulator : Decoder.Acc := {
 module := {types:=ModuleFields.types,funcs:=[],tables:=ModuleFields.tables,mems:=ModuleFields.mems,globals:=ModuleFields.globals,elem:=[],start:=none,data:=ModuleFields.data,imports:=ModuleFields.imports,exports:=ModuleFields.exports},
 functionTypes:=ModuleFields.functionTypes,code:=CodeFields.codes}
/-- Actual header, ordering, envelopes, callbacks and custom section consume
all 4604 shipped bytes. No successful whole-module parse is assumed. -/
theorem reader_decoded : complete (FoldReader.reader ({} : Decoder.Acc) Decoder.readSection) (window 0 4604)=.ok accumulator := by cbv
/-- Foundation foldSections consumes the exact flat binary. -/
theorem folded : foldSections ModuleImage.bytes ({} : Decoder.Acc) Decoder.readSection=.ok accumulator := by
  rw [FoldReader.fold_reader]
  change complete (FoldReader.reader ({} : Decoder.Acc) Decoder.readSection) (window 0 ModuleImage.bytes.size)=.ok accumulator
  rw [CodeCursor.buffer_size]
  exact reader_decoded
/-- Exact type/code lengths agree; this is not an assumed decoder guard. -/
theorem counts : accumulator.functionTypes.length=32 ∧ accumulator.code.length=32 := by constructor <;> rfl
/-- Pairing the decoded types and bodies yields the full candidate module. -/
theorem paired : {accumulator.module with funcs:=List.zipWith (fun t c=> (⟨.typeidx t,c.locals,c.expr⟩ : ModuleFunc)) accumulator.functionTypes accumulator.code}=ModuleImage.module := by
  change {accumulator.module with funcs:=List.zipWith (fun t c=> (⟨.typeidx t,c.locals,c.expr⟩ : ModuleFunc)) ModuleFields.functionTypes CodeFields.codes}=ModuleImage.module
  rw [CodeFields.module_functions]
  rfl
/-- Complete actual decoder success of ALL 4604 bytes, not isolated sections. -/
theorem decoded : Decoder.decode ModuleImage.bytes=.ok ModuleImage.module := by
  unfold Decoder.decode
  rw [folded]
  change Except.ok {accumulator.module with funcs:=List.zipWith (fun t c=> (⟨.typeidx t,c.locals,c.expr⟩ : ModuleFunc)) accumulator.functionTypes accumulator.code}=Except.ok ModuleImage.module
  rw [paired]
/-- The exact shipped72-block runtime has this same actual decoded AST. -/
theorem shipped_decoded : Decoder.decode EvconRepairBinary.bytes=.ok ModuleImage.module := by
  rw [ModuleInitialization.current_bytes]
  exact decoded
end SectorLisp.WasmBridge.WholeModule
#print axioms SectorLisp.WasmBridge.WholeModule.reader_decoded
#print axioms SectorLisp.WasmBridge.WholeModule.folded
#print axioms SectorLisp.WasmBridge.WholeModule.counts
#print axioms SectorLisp.WasmBridge.WholeModule.paired
#print axioms SectorLisp.WasmBridge.WholeModule.decoded
#print axioms SectorLisp.WasmBridge.WholeModule.shipped_decoded
