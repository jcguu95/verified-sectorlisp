import SlispCompiler.Correctness.FullImageGetTokenKeyboardQueueResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Reinterpret the actual BP as semantic cache after a proved length producer.
This changes the representation, never the executed machine.
Aided by Muse Spark and Codex. -/
theorem fullImage_original_cache_view_resources
    {image : Image} {semantic : RuntimeEvalState} {actual : State} {cache : Word} {limit reserve : Nat}
    (pre : FullImageExecutionPre image semantic (setReg actual .bp cache) limit reserve) :
    FullImageExecutionPre image (fullImageKeyboardCachedSemantic semantic (actual.regs .bp)) actual limit reserve := by
  have old := pre.representation.runtime.evaluation.heap
  have heap : MachineHeap actual semantic.eval.data.heap semantic.eval.data.next :=
    ⟨old.ds,old.capacity,old.frontier,old.domain,old.children,old.encoded⟩
  have symbols : SymbolScanRep actual 0 semantic.records semantic.finish := by
    apply symbol_scan_frame pre.representation.runtime.symbols
    intro offset bound;rfl
  have spare : ReaderSpareBytes actual semantic.finish limit := reader_spare_readonly_frame pre.representation.spare rfl rfl
  have representation : RuntimeSpareRep (fullImageKeyboardCachedSemantic semantic (actual.regs .bp)) actual limit :=
    ⟨⟨⟨heap,pre.representation.runtime.evaluation.atomic,rfl⟩,
      symbols⟩,spare⟩
  have room : RuntimeStackRoom (fullImageKeyboardCachedSemantic semantic (actual.regs .bp)) actual limit reserve :=
    ⟨pre.room.lower,pre.room.upper,pre.room.spare,pre.room.atomic⟩
  exact ⟨representation,room,pre.nativeCode,pre.runtimeWrites,pre.patchedRuntime,pre.codeSegment,pre.dataSegment,
    pre.stackSegment,pre.extraSegment,pre.bx,pre.direction⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_original_cache_view_resources
