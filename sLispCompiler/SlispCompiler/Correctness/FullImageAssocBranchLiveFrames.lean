import SlispCompiler.Correctness.FullImageAssocBranchFrames
import SlispCompiler.Correctness.FullImageEvalEntryLiveBiosEvents
import SlispCompiler.Correctness.FullImageNativeNilEvalLiveBiosEvents
import SlispCompiler.Correctness.FullImageDispatchMissRuntimeLiveBiosEvents
import SlispCompiler.Correctness.FullImageStackBoundaryWordFrame
import SlispCompiler.Correctness.FullImageEvconPredicateCallLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconReturnDispatchLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconSkipLiveBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Actual current-source atom/finite Evcon execution.
Aided by Muse Spark and Codex. -/
theorem fullCompile_assoc_branch_execution_live {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImagePairlisQueuedQuiet before before 0x75 381 382) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=fullImageAssocBranchArch before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.prefetch=(if !before.bus.machine.arch.flags.zero then
        {bytes:=[],nextOffset:=(fullImageAssocBranchArch before.bus.machine.arch).ip}
        else (fullImageGcPairConsumed before.bus.machine 382 0x3cf9).prefetch) ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  obtain ⟨run,core⟩ := fullCompile_assoc_branch_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform quiet
  obtain ⟨arch,regs,segments,memory,flags,world,inputs⟩ := fullImage_assoc_branch_returned_frame profiles before
  have common := pre.readonly_control memory segments regs (congrArg SectorLisp.X86.Flags.direction flags)
  have words (offset : Word) : SectorLisp.X86.loadWord (fullImageAssocBranchReturned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  exact ⟨fullImageAssocBranchReturned profiles before,_,run,core,arch,common,
    fullImage_assoc_branch_returned_queue profiles before,words,fullImage_assoc_branch_returned_ready profiles before quiet.toNativeReady⟩

end SlispCompiler.Correctness
