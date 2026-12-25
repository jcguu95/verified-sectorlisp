import SlispCompiler.Correctness.FullImagePairlisLodsAction
import SlispCompiler.Correctness.FullImageGcEventQuiet

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePairlisLodsData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageRetFreshConsumed before.bus.machine}
    before.bus.machine.arch.memory []
def fullImagePairlisLodsRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImagePairlisLodsDecoded.instruction before.bus.machine
    (fullImagePairlisLodsData before) (fullImagePairlisLodsArch before.bus.machine.arch)
def fullImagePairlisLodsReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImagePairlisLodsRetired profiles before) before.inputs

/-- The compiler-preserved AD/FF RAM word retains the true PUSH opcode. -/
theorem fullCompile_pairlis_lods_word {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (next : machine.prefetch.nextOffset = 348) :
    machine.arch.memory (fullImageRetCodeAddress machine) = 0xad ∧ fullImageRetCodeWord machine = 0xffad := by
  have window := fullCompile_pairlis_originalWindow compiled runtime (offset := 348) (length := 2) (by decide) (by decide)
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 348) = 0xad := window 0 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 349) = 0xff := window 1 (by decide)
  refine ⟨by simpa only [fullImageRetCodeAddress,next,cs] using low,?_⟩
  unfold fullImageRetCodeWord SectorLisp.X86.read16
  rw [fullImageRetCodeAddress,next,cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 348+1 =
    SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 349 by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high]
  rfl

def fullCompile_pairlis_lods_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 348) (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageRetFreshConsumed machine) machine.arch.memory machine.arch.memory := {
  events := fullImageFreshOpcodeEvents machine 0xad
  bytes := [0xad],decoded := fullImagePairlisLodsDecoded
  actualParse := rfl,exhausted := rfl
  read := fullImage_fresh_opcode_read machine 0xad fresh (fullCompile_pairlis_lods_word compiled runtime cs next).1 owner }

theorem fullImage_pairlis_lods_returned_arch (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImagePairlisLodsReturned profiles before).bus.machine.arch = fullImagePairlisLodsArch before.bus.machine.arch := by
  exact Retirement.finish_keeps_actual_arch fullImagePairlisLodsDecoded.instruction before.bus.machine
    {(fullImagePairlisLodsData before).bus.machine with arch := fullImagePairlisLodsArch before.bus.machine.arch} .completed profiles.trapSampling

/-- Genuine RAM source read epochs, fetched AD and retirement construct the
actual LODSW step, including both data-word alignments. -/
theorem fullCompile_pairlis_lods_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 348)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshOpcodeEvents before.bus.machine 0xad)
        (fullImageGcReadEpochEvents (fullImagePairlisLodsBeats before.bus.machine.arch))
        (fullImagePairlisLodsBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImagePairlisLodsReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImagePairlisLodsReturned profiles before).bus.machine.arch ∧
    (fullImagePairlisLodsReturned profiles before).bus.machine.arch = SectorLisp.X86.pairlisArgument before.bus.machine.arch := by
  let parsed := fullCompile_pairlis_lods_parsed compiled runtime cs quiet.queue (quiet.cursor.trans entry) quiet.owner
  have grant : BusControl.grantDecision (fullImagePairlisLodsData before).bus before.inputs.hold = none := by
    simpa [fullImagePairlisLodsData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageRetFreshConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before := fullImagePairlisLodsData before)
    (fullImagePairlisLodsAddress before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImagePairlisLodsBeats before.bus.machine.arch))
      (fullImagePairlisLodsBeats before.bus.machine.arch) (fullImagePairlisLodsRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImagePairlisLodsData before) (fullImagePairlisLodsArch before.bus.machine.arch) rfl history
      (fullImage_pairlis_lods_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events (fullImageGcReadEpochEvents (fullImagePairlisLodsBeats before.bus.machine.arch))
        (fullImagePairlisLodsBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImagePairlisLodsReturned profiles before)) := RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _ (fullImagePairlisLodsRetired profiles before) before.inputs
      operate quiet.boundary quiet.running quiet.decision epoch)
  have same := (fullImage_pairlis_lods_returned_arch profiles before).trans (fullImage_pairlis_lods_arch before.bus.machine.arch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImagePairlisLodsReturned profiles before).bus.machine.arch := by
    rw [same];exact fullCompile_pairlis_site_core .argument false compiled runtime cs entry
  exact ⟨run,core,same⟩

end SlispCompiler.Correctness
