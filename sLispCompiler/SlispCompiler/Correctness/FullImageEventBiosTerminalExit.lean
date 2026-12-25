import SlispCompiler.Correctness.FullImageEventBiosNativeExecution
import SlispCompiler.Correctness.FullImageTerminalSourceReturn
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
/- Join the evaluator's actual terminal return to the compiler's agreed exit.
   This does not assume or prove the missing full controller prologue.
   Aided by Muse Spark and Codex. -/
theorem fullImage_event_terminal_exit_post {image : Image}
    {input output : AssemblyConcrete.RuntimeEvalState} {world finalWorld : SectorLisp.X86.BiosWorld}
    {before final : InputControl.State Memory} {limit reserve : Nat} {result : Ptr}
    (arch : before.bus.machine.arch=nativeEntryAfterCall image (loadEventBiosImage image world))
    (entry : FullImageEvalEntry image input before.bus.machine.arch limit reserve)
    (returned : FullImageEvalSourceTerminalFirmwareReturn image output before final limit reserve image.initialEnvironment result)
    (externalWorld : output.eval.world=finalWorld) :
    ExitPost image output result final.bus.machine.arch finalWorld := by
  refine ⟨returned.common.codeSegment,returned.returnIP.trans entry.returnAddress,
    returned.resultWord,?_,externalWorld,returned.common.representation.runtime,
    returned.common.nativeCode,returned.common.runtimeWrites⟩
  rw [returned.returnSP,arch,(nativeEntryAfterCall_registers
    (image:=image) (machine:=loadEventBiosImage image world)).2.2,BitVec.sub_add_cancel]
  change (loadBiosImage image).regs .sp=BitVec.ofNat 16 image.layout.stackTop
  exact (loadBiosImage_registers image).2.2.2.1
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_event_terminal_exit_post
