import SlispCompiler.Correctness.FullImageQuoteValueParse
import SlispCompiler.Correctness.FullImageNativeEventReady

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageQuoteValueData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageFreshOddPairConsumed before.bus.machine 385} before.bus.machine.arch.memory []
def fullImageQuoteValueRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageAssocValueDecoded.instruction before.bus.machine
    (fullImageQuoteValueData before) (fullImageAssocValueArch before.bus.machine.arch)
def fullImageQuoteValueReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageQuoteValueRetired profiles before) before.inputs

theorem fullImage_quote_value_returned_arch (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageQuoteValueReturned profiles before).bus.machine.arch=fullImageAssocValueArch before.bus.machine.arch :=
  Retirement.finish_keeps_actual_arch fullImageAssocValueDecoded.instruction before.bus.machine
    {(fullImageQuoteValueData before).bus.machine with arch:=fullImageAssocValueArch before.bus.machine.arch} .completed profiles.trapSampling

/-- Fresh QUOTE Car385 reads the real DS:DI value after actual8B/05/C3 fetch. The original operand bus and retirement retain the same successor. -/
theorem fullCompile_quote_value_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip=385)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshOddPairEvents before.bus.machine 385)
        (fullImageGcReadEpochEvents (fullImageEvCadrMovBeats true before.bus.machine.arch))
        (fullImageEvCadrMovBeats true before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageQuoteValueReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageQuoteValueReturned profiles before).bus.machine.arch := by
  let parsed := fullCompile_quote_value_parsed compiled runtime cs quiet.queue (quiet.cursor.trans entry) quiet.owner
  have grant : BusControl.grantDecision (fullImageQuoteValueData before).bus before.inputs.hold=none := by
    simpa [fullImageQuoteValueData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageFreshOddPairConsumed,fullImageGcPairConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before:=fullImageQuoteValueData before)
    (fullImageEvCadrMovAddress true before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageEvCadrMovBeats true before.bus.machine.arch))
      (fullImageEvCadrMovBeats true before.bus.machine.arch) (fullImageQuoteValueRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImageQuoteValueData before) (fullImageAssocValueArch before.bus.machine.arch) rfl history
      (fullImage_evcadr_mov_action true profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImageQuoteValueReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageQuoteValueRetired profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageQuoteValueReturned profiles before).bus.machine.arch := by
    rw [fullImage_quote_value_returned_arch]
    have same := fullImage_evcadr_mov_arch true before.bus.machine.arch
    rw [show fullImageAssocValueArch before.bus.machine.arch=SectorLisp.X86.FullCore.execute (SectorLisp.X86.assocSiteInstruction .value) 2 before.bus.machine.arch from same]
    exact fullCompile_assoc_site_core .value compiled runtime cs entry
  exact ⟨run,core⟩

end SlispCompiler.Correctness
