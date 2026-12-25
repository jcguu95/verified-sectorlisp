import SlispCompiler.Correctness.FullImageAssocSkipAction
import SlispCompiler.Correctness.FullImageAssocBranchEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullCompile_assoc_skip_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (queued : machine.prefetch.bytes=[0x3c]) (next : machine.prefetch.nextOffset=384)
    (owner : machine.busOwner=.cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcPairConsumed machine 384 0x8baf) machine.arch.memory machine.arch.memory := by
  have window := fullCompile_assoc_originalWindow compiled runtime (offset:=383) (length:=3) (by decide) (by decide)
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 384)=0xaf := window 1 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 385)=0x8b := window 2 (by decide)
  have word : SectorLisp.X86.read16 machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) 384)=0x8baf := by
    unfold SectorLisp.X86.read16
    rw [cs,show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 384+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 385 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl,low,high]
    rfl
  exact {
    events := fullImageGcPairEvents machine 384 0x3c 0x8baf
    bytes := [0x3c,0xaf]
    decoded := fullImageAssocSkipDecoded
    actualParse := rfl
    exhausted := rfl
    read := fullImageGc_queued_pair queued next owner
      (by rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide) word }

def fullImageAssocSkipData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageGcPairConsumed before.bus.machine 384 0x8baf}
    before.bus.machine.arch.memory []
def fullImageAssocSkipRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageAssocSkipDecoded.instruction before.bus.machine
    (fullImageAssocSkipData before) (fullImageAssocSkipArch before.bus.machine.arch)
def fullImageAssocSkipReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageAssocSkipRetired profiles before) before.inputs

theorem fullImage_assoc_skip_returned_arch (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageAssocSkipReturned profiles before).bus.machine.arch=fullImageAssocSkipArch before.bus.machine.arch :=
  Retirement.finish_keeps_actual_arch fullImageAssocSkipDecoded.instruction before.bus.machine
    {(fullImageAssocSkipData before).bus.machine with arch:=fullImageAssocSkipArch before.bus.machine.arch} .completed profiles.trapSampling

/-- CMP consumes actual3C and AF immediate,retaining the real value MOV8B. -/
theorem fullCompile_assoc_skip_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0x3c 383 384) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageGcPairEvents before.bus.machine 384 0x3c 0x8baf) [] [] before.inputs))
      (.ordinary (fullImageAssocSkipReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageAssocSkipReturned profiles before).bus.machine.arch := by
  let parsed := fullCompile_assoc_skip_parsed compiled runtime cs quiet.queue quiet.cursor quiet.owner
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events [] []
      (fullImageAssocSkipRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed quiet.idle quiet.acknowledge
      none [] (fullImageAssocSkipData before) (fullImageAssocSkipArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl (fullImageAssocSkipData before) before.inputs quiet.noReset)
      (fullImage_assoc_skip_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events [] [] before.inputs)) (.ordinary (fullImageAssocSkipReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] [] (fullImageAssocSkipRetired profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageAssocSkipReturned profiles before).bus.machine.arch := by
    rw [fullImage_assoc_skip_returned_arch,fullImage_assoc_skip_arch]
    exact fullCompile_assoc_site_core .skip compiled runtime cs quiet.entry
  exact ⟨run,core⟩

end SlispCompiler.Correctness
