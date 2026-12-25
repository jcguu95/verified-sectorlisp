import SlispCompiler.Correctness.FullImageReturnedExecutionResources
import SlispCompiler.Correctness.FullImageSourceReturnResources
import SlispCompiler.Correctness.FullImagePrintDxRepresentation
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000
/- Actual returned representation, actual DX pointer and source atomic frame
restore the original Apply caller reserve. No unchanged environment or new
caller word at a terminal one-past-SP is assumed. Aided by Muse Spark and Codex. -/
theorem fullImage_returned_source_apply_call_pre
    {image : Image} {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {before final : State} {limit reserve childReserve : Nat}
    {function arguments localEnvironment result : Ptr} {observations : List BiosEvent}
    (pre : FullImageCallPre image input before limit reserve localEnvironment)
    (source : AssemblyConcrete.Apply reader printer input function arguments localEnvironment output result observations)
    (returned : FullImageReturnedExecutionPre image output final limit childReserve)
    (stack : final.regs .sp=before.regs .sp+2)
    (upper : (before.regs .sp).toNat+3<32768)
    (dx : FullImagePrintDxRep output.eval.data.next (final.regs .dx)) :
    ∃ extended, FullImageCallPre image output final limit reserve extended := by
  obtain ⟨extended,word,bound⟩ := dx
  have room := fullImage_runtime_stack_room_return pre.room stack upper (AssemblyConcrete.apply_atomic_fields source)
  exact ⟨extended,returned.representation,room,returned.nativeCode,returned.runtimeWrites,returned.patchedRuntime,
    returned.codeSegment,returned.dataSegment,returned.stackSegment,returned.extraSegment,returned.bx,returned.direction,word,bound⟩
end SlispCompiler.Correctness
