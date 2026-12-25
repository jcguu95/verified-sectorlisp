import SlispCompiler.Correctness.FullImageAssocValueParse
import SlispCompiler.Correctness.FullImageNativeEventReady

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageAssocValueData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageGcPairConsumed before.bus.machine 386 0xc305} before.bus.machine.arch.memory []
def fullImageAssocValueRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageAssocValueDecoded.instruction before.bus.machine
    (fullImageAssocValueData before) (fullImageAssocValueArch before.bus.machine.arch)
def fullImageAssocValueReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageAssocValueRetired profiles before) before.inputs

theorem fullImage_assoc_value_returned_arch (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageAssocValueReturned profiles before).bus.machine.arch=fullImageAssocValueArch before.bus.machine.arch :=
  Retirement.finish_keeps_actual_arch fullImageAssocValueDecoded.instruction before.bus.machine
    {(fullImageAssocValueData before).bus.machine with arch:=fullImageAssocValueArch before.bus.machine.arch} .completed profiles.trapSampling

/-- Real DS:DI value read follows the original385 opcode. the actual operand bus supplies RAM and retirement keeps it. -/
theorem fullCompile_assoc_value_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0x8b 385 386) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageGcPairEvents before.bus.machine 386 0x8b 0xc305)
        (fullImageGcReadEpochEvents (fullImageEvCadrMovBeats true before.bus.machine.arch))
        (fullImageEvCadrMovBeats true before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageAssocValueReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageAssocValueReturned profiles before).bus.machine.arch := by
  let parsed := fullCompile_assoc_value_parsed compiled runtime cs quiet.queue quiet.cursor quiet.owner
  have grant : BusControl.grantDecision (fullImageAssocValueData before).bus before.inputs.hold=none := by
    simpa [fullImageAssocValueData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageGcPairConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before:=fullImageAssocValueData before)
    (fullImageEvCadrMovAddress true before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageEvCadrMovBeats true before.bus.machine.arch))
      (fullImageEvCadrMovBeats true before.bus.machine.arch) (fullImageAssocValueRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImageAssocValueData before) (fullImageAssocValueArch before.bus.machine.arch) rfl history
      (fullImage_evcadr_mov_action true profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImageAssocValueReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageAssocValueRetired profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageAssocValueReturned profiles before).bus.machine.arch := by
    rw [fullImage_assoc_value_returned_arch]
    have same := fullImage_evcadr_mov_arch true before.bus.machine.arch
    rw [show fullImageAssocValueArch before.bus.machine.arch=SectorLisp.X86.FullCore.execute (SectorLisp.X86.assocSiteInstruction .value) 2 before.bus.machine.arch from same]
    exact fullCompile_assoc_site_core .value compiled runtime cs quiet.entry
  exact ⟨run,core⟩

end SlispCompiler.Correctness
