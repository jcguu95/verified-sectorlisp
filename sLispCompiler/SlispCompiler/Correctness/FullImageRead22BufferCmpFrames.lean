import SlispCompiler.Correctness.FullImageRead22BufferCmpEvents
import SlispCompiler.Correctness.FullImageNativeEventReady
import SlispCompiler.Correctness.FullImageLiteralReturnSteps
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- Actual label22 CMP retirement readiness, architecture and natural JA77 queue.
aided by Muse Spark and Codex. -/
theorem fullImage_read22_buffer_cmp_returned_decision (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageRead22BufferCmpReturned profiles cursor before).bus.machine.arch.flags
      (fullImageRead22BufferCmpReturned profiles cursor before).bus.machine.pending
      (fullImageRead22BufferCmpReturned profiles cursor before).bus.machine.recognition
      (fullImageRead22BufferCmpReturned profiles cursor before).inputs.intr = .executeNext := by
  unfold fullImageRead22BufferCmpReturned fullImageRead22BufferCmpRetired fullImageRead22BufferCmpData fullImageGcGuardConsumed
  split
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshFourEvenConsumed,fullImageFreshFourOddConsumed,fullImageRead22BufferCmpDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageRead22BufferCmpArch,ExecutionData.advance,
        ArithmeticBus.flagged,OperandBus.refresh,Arithmetic.aluFlags,Arithmetic.carryFlags,
        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_read22_buffer_cmp_returned_noGrant (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageRead22BufferCmpReturned profiles cursor before).bus
      (fullImageRead22BufferCmpReturned profiles cursor before).inputs.hold = none := by
  unfold fullImageRead22BufferCmpReturned fullImageRead22BufferCmpRetired fullImageRead22BufferCmpData fullImageGcGuardConsumed
  split <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageRead22BufferCmpDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshFourEvenConsumed,fullImageFreshFourOddConsumed,unlocked] using noGrant

theorem fullCompile_read22_buffer_cmp_returned_queue {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 22 = .ok target) :
    (fullImageRead22BufferCmpReturned profiles (BitVec.ofNat 16 target) before).bus.machine.prefetch.bytes =
      (if fullImageGcGuardCodeAligned before.bus.machine (BitVec.ofNat 16 target) then [] else [0x77]) ∧
    (fullImageRead22BufferCmpReturned profiles (BitVec.ofNat 16 target) before).bus.machine.prefetch.nextOffset =
      BitVec.ofNat 16 (target+(if fullImageGcGuardCodeAligned before.bus.machine (BitVec.ofNat 16 target) then 4 else 5)) := by
  have frame := (fullImage_read22_buffer_cmp_returned_frame profiles (BitVec.ofNat 16 target) before).2.1
  rw [frame]
  obtain ⟨bound,loaded⟩ := fullCompile_read22_buffer_cmp_code compiled code cs found
  have fixed : before.bus.machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have pair := fullImageCode_word_bytes before.bus.machine (target+3) fixed (by omega)
  have byte := loaded 4 (0x77 : Byte) (by decide)
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine
      ((BitVec.ofNat 16 target : Word)+1+2)) = 0x77 := by
    have cur : (BitVec.ofNat 16 target : Word)+1+2 = BitVec.ofNat 16 (target+3) := by
      rw [BitVec.add_assoc]
      exact BitVec.ofNat_add_ofNat target 3
    rw [cur]
    exact pair.2.trans (by simpa only [Nat.add_assoc,show 3+1=4 by rfl] using byte)
  unfold fullImageGcGuardConsumed
  split
  · exact ⟨rfl,by
      change (BitVec.ofNat 16 target : Word)+2+2 = BitVec.ofNat 16 (target+4)
      rw [BitVec.add_assoc]
      exact BitVec.ofNat_add_ofNat target 4⟩
  · exact ⟨by simp only [fullImageFreshFourOddConsumed,high],by
      change (BitVec.ofNat 16 target : Word)+1+2+2 = BitVec.ofNat 16 (target+5)
      rw [BitVec.add_assoc,BitVec.add_assoc]
      exact BitVec.ofNat_add_ofNat target 5⟩

theorem fullImage_read22_buffer_cmp_returned_ready (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageRead22BufferCmpReturned profiles cursor before) := by
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_read22_buffer_cmp_returned_frame profiles cursor before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_read22_buffer_cmp_returned_control profiles cursor before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,reset.trans pre.previousReset,
    phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,
    trap.trans pre.noTrap,fullImage_read22_buffer_cmp_returned_noGrant profiles cursor before pre.unlocked pre.noGrant,
    fullImage_read22_buffer_cmp_returned_decision profiles cursor before pre.noNmi pre.noIntr pre.noTrap⟩

theorem fullCompile_read22_buffer_cmp_returned_core {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text=.ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 22=.ok target) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 target) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageRead22BufferCmpReturned profiles (BitVec.ofNat 16 target) before).bus.machine.arch := by
  rw [(fullImage_read22_buffer_cmp_returned_frame profiles (BitVec.ofNat 16 target) before).1,fullImage_read22_buffer_cmp_arch]
  obtain ⟨actual,error,actualFound,_,base,whole,_⟩ := fullCompile_getToken_finish_bytes compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (nativeGetTokenBufferCompared before.bus.machine.arch) :=
    fullImage_literal_four_runtime_step (b0:=0x3b) (b1:=0x3e) (b2:=0xfe) (b3:=0xff) base
      (by simpa [List.take_take,List.map_append,relativeBytes,wordBytes] using congrArg (List.take 4) whole)
      code cs entry (by decide) (by decide) (by decide) (by decide) (by intro tail;rfl)
  exact SectorLisp.X86.ArchitectureCore.base_step_lift cpu
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read22_buffer_cmp_returned_ready
#print axioms SlispCompiler.Correctness.fullCompile_read22_buffer_cmp_returned_core
#print axioms SlispCompiler.Correctness.fullCompile_read22_buffer_cmp_returned_queue
