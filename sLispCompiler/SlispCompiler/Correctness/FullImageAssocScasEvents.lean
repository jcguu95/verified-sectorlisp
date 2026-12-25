import SlispCompiler.Correctness.FullImageAssocScasAction
import SlispCompiler.Correctness.FullImageGcEventQuiet

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageAssocScasData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageRetFreshConsumed before.bus.machine}
    before.bus.machine.arch.memory []
def fullImageAssocScasRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageAssocScasDecoded.instruction before.bus.machine
    (fullImageAssocScasData before) (fullImageAssocScasArch before.bus.machine.arch)
def fullImageAssocScasReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageAssocScasRetired profiles before) before.inputs

/-- The compiler-preserved AF/75 RAM word retains the true JNE opcode. -/
theorem fullCompile_assoc_scas_word {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (next : machine.prefetch.nextOffset = 380) :
    machine.arch.memory (fullImageRetCodeAddress machine) = 0xaf ∧ fullImageRetCodeWord machine = 0x75af := by
  have window := fullCompile_assoc_originalWindow compiled runtime (offset := 380) (length := 2) (by decide) (by decide)
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 380) = 0xaf := window 0 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 381) = 0x75 := window 1 (by decide)
  refine ⟨by simpa only [fullImageRetCodeAddress,next,cs] using low,?_⟩
  unfold fullImageRetCodeWord SectorLisp.X86.read16
  rw [fullImageRetCodeAddress,next,cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 380+1 =
    SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 381 by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high]
  rfl

def fullCompile_assoc_scas_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 380) (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageRetFreshConsumed machine) machine.arch.memory machine.arch.memory := {
  events := fullImageFreshOpcodeEvents machine 0xaf
  bytes := [0xaf],decoded := fullImageAssocScasDecoded
  actualParse := rfl,exhausted := rfl
  read := fullImage_fresh_opcode_read machine 0xaf fresh (fullCompile_assoc_scas_word compiled runtime cs next).1 owner }

theorem fullImage_assoc_scas_returned_arch (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageAssocScasReturned profiles before).bus.machine.arch = fullImageAssocScasArch before.bus.machine.arch := by
  exact Retirement.finish_keeps_actual_arch fullImageAssocScasDecoded.instruction before.bus.machine
    {(fullImageAssocScasData before).bus.machine with arch := fullImageAssocScasArch before.bus.machine.arch} .completed profiles.trapSampling

/-- Genuine RAM source read epochs, fetched AD and retirement construct the
actual SCASW step, including both data-word alignments. -/
theorem fullCompile_assoc_scas_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 380)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshOpcodeEvents before.bus.machine 0xaf)
        (fullImageGcReadEpochEvents (fullImageAssocScasBeats before.bus.machine.arch))
        (fullImageAssocScasBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageAssocScasReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageAssocScasReturned profiles before).bus.machine.arch ∧
    (fullImageAssocScasReturned profiles before).bus.machine.arch = SectorLisp.X86.FullCore.execute .scasw 1 before.bus.machine.arch := by
  let parsed := fullCompile_assoc_scas_parsed compiled runtime cs quiet.queue (quiet.cursor.trans entry) quiet.owner
  have grant : BusControl.grantDecision (fullImageAssocScasData before).bus before.inputs.hold = none := by
    simpa [fullImageAssocScasData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageRetFreshConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before := fullImageAssocScasData before)
    (fullImageAssocScasAddress before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageAssocScasBeats before.bus.machine.arch))
      (fullImageAssocScasBeats before.bus.machine.arch) (fullImageAssocScasRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImageAssocScasData before) (fullImageAssocScasArch before.bus.machine.arch) rfl history
      (fullImage_assoc_scas_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events (fullImageGcReadEpochEvents (fullImageAssocScasBeats before.bus.machine.arch))
        (fullImageAssocScasBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageAssocScasReturned profiles before)) := RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _ (fullImageAssocScasRetired profiles before) before.inputs
      operate quiet.boundary quiet.running quiet.decision epoch)
  have same := (fullImage_assoc_scas_returned_arch profiles before).trans (fullImage_assoc_scas_arch before.bus.machine.arch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageAssocScasReturned profiles before).bus.machine.arch := by
    rw [same];exact fullCompile_assoc_site_core .compare compiled runtime cs entry
  exact ⟨run,core,same⟩

end SlispCompiler.Correctness
