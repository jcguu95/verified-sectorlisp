import SlispCompiler.Correctness.FullImageNativeJumpContinuation
import SlispCompiler.Correctness.FullImageNativeBranchFrames

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- The same actual relocated jump preserves source/resources and reaches a
fresh quiet boundary, with a canonical architectural endpoint. -/
theorem fullImage_native_jump_resources (queued : Bool) {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {site target limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (loaded : NativeGcRelativeJumpLoaded image before.bus.machine.arch site target)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+3≤65536)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xe9] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch (BitVec.ofNat 16 target) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let displacement : Word := BitVec.ofNat 16 (target+65536-(site+3))
  let final := fullImageNearJumpReturned profiles displacement before
  have run := fullImage_native_jump_event_step queued profiles haltProfile waitProfile (fullImage_native_jump_bytes_of_loaded loaded cs)
    fixed bound queue next oddQueued ready.owner platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  rw [fullImage_native_jump_returned_eq] at run
  have core := fullImage_native_jump_returned_core queued profiles site target before loaded cs entry
  have ip := fullImage_native_jump_returned_ip queued profiles site target before bound entry
  rw [fullImage_native_jump_returned_eq] at core ip
  obtain ⟨queueEq,cursorEq,ipEq,regs,segments,memory,flags,world,inputs⟩ := fullImageNearJump_returned_frame profiles displacement before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImageNearJump_returned_control profiles displacement before
  have arch : final.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch (BitVec.ofNat 16 target) := by
    change SectorLisp.X86.setIp before.bus.machine.arch (before.bus.machine.arch.ip+3+displacement)=_
    have selected : before.bus.machine.arch.ip+3+displacement=BitVec.ofNat 16 target := ip
    rw [selected]
  have common := pre.readonly_control memory segments regs (by rw [flags])
  have finalData : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have quiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨world.trans memory.symm,inputs,queueEq,cursorEq.trans ipEq.symm,owner.trans ready.owner,running,
      by rw [inputs];exact ready.noReset,reset.trans ready.previousReset,phase.trans ready.boundary,idle.trans ready.idle,
      ack.trans ready.acknowledge,unlocked,nmi.trans ready.noNmi,by rw [inputs];exact ready.noIntr,by rw [flags];exact ready.noTrap,
      fullImageNearJump_returned_noGrant profiles displacement before ready.unlocked ready.noGrant,
      fullImageNearJump_returned_decision profiles displacement before ready.noNmi ready.noIntr ready.noTrap⟩
  exact ⟨final,_,.next run (.refl _),.succ core (.zero _),arch,common,finalData,words,quiet⟩

end SlispCompiler.Correctness
