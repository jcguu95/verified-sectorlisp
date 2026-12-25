import SlispCompiler.Correctness.FullImageNopFreshEvents
import SlispCompiler.Correctness.FullImageGcPaddingCode
import SlispCompiler.Correctness.FullImageGcEventQuiet
import SectorLisp.X86.EvalGcPadding

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

inductive FullImageGcNopPairSite where | first | second | third
  deriving DecidableEq
namespace FullImageGcNopPairSite
def offset : FullImageGcNopPairSite → Nat | .first => 440 | .second => 442 | .third => 444
end FullImageGcNopPairSite

def fullImageGcNopPairReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :=
  fullImageNopQueuedReturned profiles (fullImageNopFreshReturned profiles before)

theorem fullCompile_gc_nop_pair_word {text : String} {image : Image} {machine : Machine}
    (site : FullImageGcNopPairSite) (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (next : machine.prefetch.nextOffset = BitVec.ofNat 16 site.offset) :
    machine.arch.memory (fullImageRetCodeAddress machine) = 0x90 ∧
    fullImageRetCodeWord machine = 0x9090 := by
  have window := fullCompile_gcPadding_originalWindow compiled runtime (offset := site.offset) (length := 2)
    (by cases site <;> decide) (by cases site <;> decide)
  have low : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 site.offset)) = 0x90 := by cases site <;> exact window 0 (by decide)
  have high : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment)
      (BitVec.ofNat 16 (site.offset+1))) = 0x90 := by cases site <;> exact window 1 (by decide)
  refine ⟨by simpa only [fullImageRetCodeAddress,next,cs] using low,?_⟩
  unfold fullImageRetCodeWord SectorLisp.X86.read16
  rw [fullImageRetCodeAddress,next,cs]
  have adjacent : SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 site.offset)+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) (BitVec.ofNat 16 (site.offset+1)) := by
    rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; cases site <;> rfl
  rw [adjacent,low,high];rfl

theorem fullImage_gc_nop_pair_quiet (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (site : FullImageGcNopPairSite) (cs : before.bus.machine.arch.segments .cs = 0x2000)
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 site.offset)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 site.offset)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    FullImageGcRecursiveEventQuiet before (fullImageGcNopPairReturned profiles before) := by
  have grant1 := fullImage_nop_fresh_returned_noGrant profiles before quiet.unlocked quiet.noGrant
  have grant2 := fullImage_nop_queued_returned_noGrant profiles (fullImageNopFreshReturned profiles before) rfl grant1
  have decide2 := fullImage_nop_queued_returned_decision profiles (fullImageNopFreshReturned profiles before)
    quiet.noNmi quiet.noIntr quiet.noTrap
  refine {
    world := rfl, inputs := rfl, queue := rfl, cursor := ?_, owner := quiet.owner,
    running := rfl, noReset := quiet.noReset, previousReset := quiet.previousReset,
    boundary := quiet.boundary, idle := quiet.idle, acknowledge := quiet.acknowledge,
    unlocked := rfl, noNmi := quiet.noNmi, noIntr := quiet.noIntr, noTrap := quiet.noTrap,
    noGrant := grant2, decision := decide2 }
  change (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset = _
  simp [fullImageGcNopPairReturned,fullImageNopQueuedReturned,fullImageNopFreshReturned,
    InputControl.afterInstruction,fullImageNopQueuedRetired,fullImageNopFreshRetired,ExecutionPhases.retire,
    fullImageNopQueuedData,fullImageNopFreshData,ExecutionPhases.begin,ExecutionData.beginInstruction,
    fullImageNopQueuedConsumed,fullImageRetFreshConsumed,fullImageNopQueuedDecoded,Retirement.finishData,
    Retirement.needsQueueReset,fullImageNopQueuedArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,
    SectorLisp.X86.setReg,next,entry,cs,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical]
  cases site <;> rfl

/-- Two actual NOPs share the aligned RAM response; the second consumes the
retained high byte. No extra fetch or successful architecture history input. -/
theorem fullCompile_gc_nop_pair_events {text : String} {image : Image} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} (site : FullImageGcNopPairSite)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 site.offset)
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 site.offset)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
      [.ordinary (.instruction (fullImageFreshOpcodeEvents before.bus.machine 0x90) [] [] before.inputs),
       .ordinary (.instruction [.consumed true 0x90] [] [] before.inputs)]
      (.ordinary (fullImageGcNopPairReturned profiles before)) ∧
    FullImageGcRecursiveEventQuiet before (fullImageGcNopPairReturned profiles before) := by
  obtain ⟨low,word⟩ := fullCompile_gc_nop_pair_word site compiled runtime cs next
  have fixed : before.bus.machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have step1 := fullImage_nop_fresh_event_step profiles haltProfile waitProfile quiet.queue low quiet.owner
    platform quiet.world quiet.running quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision
  have queued : (fullImageNopFreshReturned profiles before).bus.machine.prefetch.bytes = [0x90] := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes = [0x90]
    simp [fullImageRetFreshConsumed,PrefetchBus.target,BusAccess.Target.aligned,SectorLisp.X86.physical,fixed,next,word]
    cases site <;> rfl
  have decide1 := fullImage_nop_fresh_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap
  have step2 := fullImage_nop_queued_event_step profiles haltProfile waitProfile queued platform rfl
    rfl quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge decide1
  exact ⟨RunControl.Steps.next step1
    (RunControl.Steps.next step2 (RunControl.Steps.refl _)),
    fullImage_gc_nop_pair_quiet profiles before site fixed next entry quiet⟩

theorem fullImage_gc_nop_pair_arch (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageGcNopPairReturned profiles before).bus.machine.arch =
      SectorLisp.X86.execute (.xchgReg .ax .ax) 1 (SectorLisp.X86.execute (.xchgReg .ax .ax) 1 before.bus.machine.arch) := rfl

theorem fullImage_gc_nop_pair_frame (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (∀ r, (fullImageGcNopPairReturned profiles before).bus.machine.arch.regs r = before.bus.machine.arch.regs r) ∧
    (fullImageGcNopPairReturned profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageGcNopPairReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageGcNopPairReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageGcNopPairReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+2 := by
  refine ⟨?_,rfl,rfl,rfl,?_⟩
  · intro r;cases r <;> rfl
  · change before.bus.machine.arch.ip+1+1 = before.bus.machine.arch.ip+2
    rw [BitVec.add_assoc];rfl

theorem fullCompile_gc_nop_pair_core {text : String} {image : Image} (site : FullImageGcNopPairSite)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 site.offset) :
    SectorLisp.X86.ArchitectureCore.Steps 2 before.bus.machine.arch (fullImageGcNopPairReturned profiles before).bus.machine.arch := by
  have step1 : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageNopFreshReturned profiles before).bus.machine.arch :=
    fullImageGcOriginal_core_step (instruction := .xchgReg .ax .ax) (length := 1) (fullCompile_gcPadding_originalWindow compiled runtime (offset := site.offset) (length := 1)
      (by cases site <;> decide) (by cases site <;> decide)) cs entry (by decide) (by cases site <;> decide)
      (by intro suffix;cases site <;> cases suffix <;> rfl)
  have ip1 : (fullImageNopFreshReturned profiles before).bus.machine.arch.ip = BitVec.ofNat 16 (site.offset+1) := by
    change before.bus.machine.arch.ip+1 = _
    rw [entry];cases site <;> rfl
  have runtime1 : RuntimePatchesLoaded image (fullImageNopFreshReturned profiles before).bus.machine.arch := runtime
  have cs1 : (fullImageNopFreshReturned profiles before).bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment := cs
  have step2 : SectorLisp.X86.ArchitectureCore.Step (fullImageNopFreshReturned profiles before).bus.machine.arch
      (fullImageGcNopPairReturned profiles before).bus.machine.arch :=
    fullImageGcOriginal_core_step (instruction := .xchgReg .ax .ax) (length := 1)
      (fullCompile_gcPadding_originalWindow compiled runtime1 (offset := site.offset+1) (length := 1)
        (by cases site <;> decide) (by cases site <;> decide)) cs1 ip1 (by decide) (by cases site <;> decide)
      (by intro suffix;cases site <;> cases suffix <;> rfl)
  exact SectorLisp.X86.ArchitectureCore.Steps.succ step1 (SectorLisp.X86.ArchitectureCore.Steps.succ step2 (.zero _))

end SlispCompiler.Correctness
