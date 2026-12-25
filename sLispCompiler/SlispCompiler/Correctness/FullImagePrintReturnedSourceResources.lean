import SlispCompiler.Correctness.FullImageReturnedExecutionResources
import SectorLisp.AssemblyConcretePrimitiveState
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/- Same returned resources across the actual source runtimePrinted update.
Aided by Muse Spark and Codex. -/
theorem FullImageReturnedExecutionPre.printed_source
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {machine : SectorLisp.X86.State}
    {limit reserve : Nat} (pre : FullImageReturnedExecutionPre image semantic machine limit reserve)
    (requests : List SectorLisp.X86.TeletypeRequest) :
    FullImageReturnedExecutionPre image (AssemblyConcrete.runtimePrinted semantic requests) machine limit reserve :=
  ⟨⟨⟨⟨pre.representation.runtime.evaluation.heap,pre.representation.runtime.evaluation.atomic,
      pre.representation.runtime.evaluation.cache⟩,pre.representation.runtime.symbols⟩,pre.representation.spare⟩,
    ⟨pre.room.lower,pre.room.upper,pre.room.spare,pre.room.atomic⟩,pre.nativeCode,pre.runtimeWrites,
    pre.patchedRuntime,pre.codeSegment,pre.dataSegment,pre.stackSegment,pre.extraSegment,pre.bx,pre.direction⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageReturnedExecutionPre.printed_source
