import SlispCompiler.Correctness.FullImageGcNop6Events
import SlispCompiler.Correctness.FullImageGcPrepContinuation
import SlispCompiler.Correctness.FullImageFreshTwoRead

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcPaddingAddData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageFreshTwoConsumed before.bus.machine 446} before.bus.machine.arch.memory []
def fullImageGcPaddingAddRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles FullImageGcPrepKind.add.instruction before.bus.machine (fullImageGcPaddingAddData before)
    (fullImageGcPrepArch .add before.bus.machine.arch)
def fullImageGcPaddingAddReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageGcPaddingAddRetired profiles before) before.inputs

theorem fullCompile_gc_padding_add_word {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment) :
    fullImageFreshTripleWord machine 446 = 0xd200 := by
  have window := fullCompile_gcPadding_originalWindow compiled runtime (offset := 446) (length := 2) (by decide) (by decide)
  unfold fullImageFreshTripleWord SectorLisp.X86.read16
  rw [cs]
  rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 446+1 =
    SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 447 by
      rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl]
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 446) = 0x00 := window 0 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 447) = 0xd2 := window 1 (by decide)
  rw [low,high];rfl

def fullCompile_gc_padding_add_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 446) (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageFreshTwoConsumed machine 446) machine.arch.memory machine.arch.memory := by
  have read := fullImage_fresh_two_read true machine 446 fresh next owner (by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide)
  rw [fullCompile_gc_padding_add_word compiled runtime cs] at read
  exact {
    events := fullImageFreshTwoEvents true machine 446,bytes := [0x00,0xd2],decoded := FullImageGcPrepKind.add.decoded,
    actualParse := rfl,exhausted := rfl,read := read}

theorem fullCompile_gc_padding_add_events {text : String} {image : Image} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 446) (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshTwoEvents true before.bus.machine 446) [] [] before.inputs))
      (.ordinary (fullImageGcPaddingAddReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageGcPaddingAddReturned profiles before).bus.machine.arch ∧
    (fullImageGcPaddingAddReturned profiles before).bus.machine.arch =
      SectorLisp.X86.RuntimeCore.execute false (SectorLisp.X86.evalGcPaddingInstruction .adjustDl) 2 before.bus.machine.arch ∧
    (fullImageGcPaddingAddReturned profiles before).bus.machine.arch.ip = 448 ∧
    FullImageGcRecursiveEventQuiet before (fullImageGcPaddingAddReturned profiles before) := by
  let parsed := fullCompile_gc_padding_add_parsed compiled runtime cs quiet.queue (quiet.cursor.trans entry) quiet.owner
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events [] []
      (fullImageGcPaddingAddRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed quiet.idle quiet.acknowledge
      none [] (fullImageGcPaddingAddData before) (fullImageGcPrepArch .add before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ quiet.noReset) (fullImageGc_prep_action .add profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshTwoEvents true before.bus.machine 446) [] [] before.inputs))
      (.ordinary (fullImageGcPaddingAddReturned profiles before)) := RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageGcPaddingAddRetired profiles before) before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have actual : (fullImageGcPaddingAddReturned profiles before).bus.machine.arch =
      SectorLisp.X86.execute (.aluByte .add .dl (.reg .dl)) 2 before.bus.machine.arch := fullImageGc_prep_arch .add _
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageGcPaddingAddReturned profiles before).bus.machine.arch := by
    rw [actual]
    exact fullImageGcOriginal_core_step (fullCompile_gcPadding_originalWindow compiled runtime (offset := 446) (length := 2)
      (by decide) (by decide)) cs entry (by decide) (by decide) (by intro suffix;cases suffix <;> rfl)
  have finalIp : (fullImageGcPaddingAddReturned profiles before).bus.machine.arch.ip = 448 := by
    change before.bus.machine.arch.ip+2 = 448;rw [entry];rfl
  have trap : (fullImageGcPaddingAddReturned profiles before).bus.machine.arch.flags.trap = false :=
    (Arithmetic.aluFlags_control .byte .add _ _ _ false).2.2.trans quiet.noTrap
  have decision := fullImageGcPrepReturned_decision .add profiles before quiet.noNmi quiet.noIntr quiet.noTrap
  have grant := fullImageGcPrepReturned_noGrant .add profiles before quiet.unlocked quiet.noGrant
  have postQuiet : FullImageGcRecursiveEventQuiet before (fullImageGcPaddingAddReturned profiles before) := {
    world := rfl,inputs := rfl,queue := rfl,cursor := by change 448 = _;rw [finalIp]
    owner := quiet.owner,running := rfl,noReset := quiet.noReset,previousReset := quiet.previousReset,
    boundary := quiet.boundary,idle := quiet.idle,acknowledge := quiet.acknowledge,
    unlocked := rfl,noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := trap,noGrant := grant,decision := decision }
  exact ⟨run,core,actual,finalIp,postQuiet⟩

end SlispCompiler.Correctness
