import SlispCompiler.Correctness.FullImageAssocEnterParse
import SlispCompiler.Correctness.FullImageNativeEventReady

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageAssocEnterData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageFreshTwoConsumed before.bus.machine 374}
    before.bus.machine.arch.memory []
def fullImageAssocEnterRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageAssocEnterDecoded.instruction before.bus.machine
    (fullImageAssocEnterData before) (fullImageAssocEnterArch before.bus.machine.arch)
def fullImageAssocEnterReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageAssocEnterRetired profiles before) before.inputs

/-- Actual fresh MOV374 retires in the SAME event/Core state, with no data bus writes. -/
theorem fullCompile_assoc_enter_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip=374) (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshTwoEvents true before.bus.machine 374) [] [] before.inputs))
      (.ordinary (fullImageAssocEnterReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageAssocEnterReturned profiles before).bus.machine.arch := by
  let parsed := fullCompile_assoc_enter_parsed compiled runtime cs quiet.queue (quiet.cursor.trans entry) quiet.owner
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events [] []
      (fullImageAssocEnterRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed quiet.idle quiet.acknowledge
      none [] (fullImageAssocEnterData before) (fullImageAssocEnterArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl (fullImageAssocEnterData before) before.inputs quiet.noReset)
      (fullImage_assoc_enter_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨quiet.noReset,quiet.previousReset,?_⟩
    rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events [] [] before.inputs)) (.ordinary (fullImageAssocEnterReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageAssocEnterRetired profiles before) before.inputs canOperate quiet.boundary quiet.running quiet.decision epoch)
  have core := fullCompile_assoc_site_core .enter compiled runtime cs entry
  exact ⟨run,core⟩

theorem fullImage_assoc_enter_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked=false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold=none) :
    BusControl.grantDecision (fullImageAssocEnterReturned profiles before).bus
      (fullImageAssocEnterReturned profiles before).inputs.hold=none := by
  simpa [BusControl.grantDecision,fullImageAssocEnterReturned,InputControl.afterInstruction,fullImageAssocEnterRetired,
    ExecutionPhases.retire,fullImageAssocEnterData,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageFreshTwoConsumed,fullImageAssocEnterDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_assoc_enter_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi=false) (noIntr : before.inputs.intr=false) (noTrap : before.bus.machine.arch.flags.trap=false) :
    InterruptControl.chooseBoundary (fullImageAssocEnterReturned profiles before).bus.machine.arch.flags
      (fullImageAssocEnterReturned profiles before).bus.machine.pending
      (fullImageAssocEnterReturned profiles before).bus.machine.recognition
      (fullImageAssocEnterReturned profiles before).inputs.intr=.executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageAssocEnterReturned,InputControl.afterInstruction,fullImageAssocEnterRetired,ExecutionPhases.retire,
      fullImageAssocEnterData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,
      fullImageAssocEnterDecoded,fullImageAssocEnterArch,SectorLisp.X86.execute,SectorLisp.X86.readOperand,SectorLisp.X86.writeOperand,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_assoc_enter_quiet (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (entry : before.bus.machine.arch.ip=374) (quiet : FullImageGcRecursiveEventQuiet before before) :
    FullImageGcRecursiveEventQuiet before (fullImageAssocEnterReturned profiles before) := by
  have cursor : (fullImageAssocEnterReturned profiles before).bus.machine.prefetch.nextOffset=
      (fullImageAssocEnterReturned profiles before).bus.machine.arch.ip := by
    change (376 : Word)=before.bus.machine.arch.ip+2
    rw [entry];rfl
  exact ⟨rfl,rfl,rfl,cursor,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
    quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_assoc_enter_noGrant profiles before quiet.unlocked quiet.noGrant,
    fullImage_assoc_enter_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩

end SlispCompiler.Correctness
