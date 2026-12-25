import SlispCompiler.Correctness.FullImageOriginalCacheViewResources
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 AssemblyConcrete
/- Rebase the represented cache and external BIOS ledger without changing
   the executed machine or claiming an execution. Aided by Muse Spark and Codex. -/
theorem FullImageExecutionPre.semantic_world_frame
    {image : Image} {semantic : RuntimeEvalState} {machine : State} {limit reserve : Nat}
    (pre : FullImageExecutionPre image semantic machine limit reserve) (world : BiosWorld) :
    FullImageExecutionPre image {semantic with eval := {semantic.eval with world := world}}
      machine limit reserve := by
  refine ⟨⟨⟨⟨pre.representation.runtime.evaluation.heap,pre.representation.runtime.evaluation.atomic,
    pre.representation.runtime.evaluation.cache⟩,pre.representation.runtime.symbols⟩,pre.representation.spare⟩,
    ⟨pre.room.lower,pre.room.upper,pre.room.spare,pre.room.atomic⟩,pre.nativeCode,pre.runtimeWrites,
    pre.patchedRuntime,pre.codeSegment,pre.dataSegment,pre.stackSegment,pre.extraSegment,pre.bx,pre.direction⟩

theorem fullImage_getToken_cache_world_resources
    {image : Image} {semantic : RuntimeEvalState} {actual : State} {cache : Word} {limit reserve : Nat}
    (pre : FullImageExecutionPre image semantic (setReg actual .bp cache) limit reserve) (world : BiosWorld) :
    FullImageExecutionPre image
      {semantic with eval := {semantic.eval with cache := actual.regs .bp, world := world}}
      actual limit reserve := by
  exact (fullImage_original_cache_view_resources pre).semantic_world_frame world
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageExecutionPre.semantic_world_frame
#print axioms SlispCompiler.Correctness.fullImage_getToken_cache_world_resources
