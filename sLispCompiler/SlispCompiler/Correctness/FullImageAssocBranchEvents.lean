import SlispCompiler.Correctness.FullImageAssocBranchParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageAssocBranchData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageGcPairConsumed before.bus.machine 382 0x3cf9}
    before.bus.machine.arch.memory []
def fullImageAssocBranchRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageAssocBranchDecoded.instruction before.bus.machine
    (fullImageAssocBranchData before) (fullImageAssocBranchArch before.bus.machine.arch)
def fullImageAssocBranchReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageAssocBranchRetired profiles before) before.inputs

theorem fullImage_assoc_branch_returned_arch (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageAssocBranchReturned profiles before).bus.machine.arch=fullImageAssocBranchArch before.bus.machine.arch :=
  Retirement.finish_keeps_actual_arch fullImageAssocBranchDecoded.instruction before.bus.machine
    {(fullImageAssocBranchData before).bus.machine with arch:=fullImageAssocBranchArch before.bus.machine.arch} .completed profiles.trapSampling

/-- Queued75 plus real F9/3C refill executes JNE381 on the SAME event/Core state. -/
theorem fullCompile_assoc_branch_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0x75 381 382) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageGcPairEvents before.bus.machine 382 0x75 0x3cf9) [] [] before.inputs))
      (.ordinary (fullImageAssocBranchReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageAssocBranchReturned profiles before).bus.machine.arch := by
  let parsed := fullCompile_assoc_branch_parsed compiled runtime cs quiet.queue quiet.cursor quiet.owner
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events [] []
      (fullImageAssocBranchRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed quiet.idle quiet.acknowledge
      none [] (fullImageAssocBranchData before) (fullImageAssocBranchArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl (fullImageAssocBranchData before) before.inputs quiet.noReset)
      (ExecutionData.Action.conditional .ne 0xf9 before.bus.machine.arch before.bus.machine.arch.memory)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events [] [] before.inputs)) (.ordinary (fullImageAssocBranchReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] [] (fullImageAssocBranchRetired profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageAssocBranchReturned profiles before).bus.machine.arch := by
    rw [fullImage_assoc_branch_returned_arch,fullImage_assoc_branch_arch]
    exact fullCompile_assoc_site_core .branch compiled runtime cs quiet.entry
  exact ⟨run,core⟩

end SlispCompiler.Correctness
