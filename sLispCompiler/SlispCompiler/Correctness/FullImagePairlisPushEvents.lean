import SlispCompiler.Correctness.FullImagePairlisCode
import SlispCompiler.Correctness.FullImagePairlisLodsResources
import SlispCompiler.Correctness.FullImageGcFreshPushData
import SlispCompiler.Correctness.FullImageFreshTwoRead

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePairlisPushDecoded : Decoded := {
  rawPrefixes := [],prefixAssessment := assessPrefixes []
  instruction := .push (.mem fullImageGcFreshPushEA)
  formValid := by decide,length := 2,remaining := [] }

def fullImagePairlisPushBeats (st : ArchitecturalState) := fullImageGcFreshPushReads st ++ fullImageGcFreshPushWrites st
def fullImagePairlisPushData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageGcPairConsumed before.bus.machine 350 0x8b31}
    before.bus.machine.arch.memory []
def fullImagePairlisPushWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImagePairlisPushData before).bus
    (fullImageGcFreshPushWorld before.bus.machine.arch),fullImageGcFreshPushWorld before.bus.machine.arch⟩
def fullImagePairlisPushRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImagePairlisPushDecoded.instruction before.bus.machine
    (fullImagePairlisPushWritten before) (gcFresh308After before.bus.machine.arch)
def fullImagePairlisPushReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImagePairlisPushRetired profiles before) before.inputs

/-- Actual compiler bytes at350/351 supply ModRM31 and retained MOV8B. -/
theorem fullCompile_pairlis_push_word {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment) :
    fullImageFreshTripleWord machine 350 = 0x8b31 := by
  have window := fullCompile_pairlis_originalWindow compiled runtime (offset := 350) (length := 2) (by decide) (by decide)
  change SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 350) = _
  unfold SectorLisp.X86.read16
  rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 350+1 =
    SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 351 by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 350) = 0x31 := window 0 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 351) = 0x8b := window 1 (by decide)
  rw [low,high];rfl

def fullCompile_pairlis_push_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queue : machine.prefetch.bytes = [0xff]) (next : machine.prefetch.nextOffset = 350) (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcPairConsumed machine 350 0x8b31) machine.arch.memory machine.arch.memory := {
  events := fullImageGcPairEvents machine 350 0xff 0x8b31
  bytes := [0xff,0x31],decoded := fullImagePairlisPushDecoded
  actualParse := rfl,exhausted := rfl
  read := fullImageGc_queued_pair queue next owner
    (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide)
    (fullCompile_pairlis_push_word compiled runtime cs) }

theorem fullImage_pairlis_push_returned_arch (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImagePairlisPushReturned profiles before).bus.machine.arch = gcFresh308After before.bus.machine.arch := by
  exact Retirement.finish_keeps_actual_arch fullImagePairlisPushDecoded.instruction before.bus.machine
    {(fullImagePairlisPushWritten before).bus.machine with arch := gcFresh308After before.bus.machine.arch} .completed profiles.trapSampling

/-- Consume genuine queuedFF, refill350, read original DS:BX+DI, write
actual SS:(SP−2), and retire to351 on one legal event/Core endpoint. -/
theorem fullCompile_pairlis_push_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImagePairlisLodsQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageGcPairEvents before.bus.machine 350 0xff 0x8b31)
        (fullImageGcReadEpochEvents (fullImagePairlisPushBeats before.bus.machine.arch))
        (fullImagePairlisPushBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImagePairlisPushReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImagePairlisPushReturned profiles before).bus.machine.arch ∧
    (fullImagePairlisPushReturned profiles before).bus.machine.arch = gcFresh308After before.bus.machine.arch := by
  let parsed := fullCompile_pairlis_push_parsed compiled runtime cs quiet.queue quiet.cursor quiet.owner
  have grant : BusControl.grantDecision (fullImagePairlisPushData before).bus before.inputs.hold = none := by
    simpa [fullImagePairlisPushData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageGcPairConsumed,BusControl.grantDecision] using quiet.noGrant
  have history : EpochInput.Steps OperandBus.ramPlatform (fullImagePairlisPushData before) before.inputs
      (fullImageGcReadEpochEvents (fullImagePairlisPushBeats before.bus.machine.arch))
      (fullImagePairlisPushBeats before.bus.machine.arch) (fullImagePairlisPushWritten before) before.inputs := by
    simpa [fullImagePairlisPushBeats,fullImageGcReadEpochEvents,fullImagePairlisPushWritten,
      fullImagePairlisPushData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcPairConsumed] using
      fullImageGc_fresh_push_epoch (before := fullImagePairlisPushData before) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImagePairlisPushBeats before.bus.machine.arch))
      (fullImagePairlisPushBeats before.bus.machine.arch) (fullImagePairlisPushRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImagePairlisPushWritten before) (gcFresh308After before.bus.machine.arch) rfl history
      (fullImageGc_fresh_push_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImagePairlisPushReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImagePairlisPushRetired profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have same := fullImage_pairlis_push_returned_arch profiles before
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImagePairlisPushReturned profiles before).bus.machine.arch := by
    rw [same];exact fullCompile_pairlis_site_core .saveTail false compiled runtime cs quiet.entry
  exact ⟨run,core,same⟩

end SlispCompiler.Correctness
