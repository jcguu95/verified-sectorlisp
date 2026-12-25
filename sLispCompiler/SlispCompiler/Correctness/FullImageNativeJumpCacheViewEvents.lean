import SlispCompiler.Correctness.FullImageNativeFallbackLiveControl
import SlispCompiler.Correctness.FullImageExecutionControlFrame
import SlispCompiler.Correctness.FullImageNativeGateCpuSteps
/- Native JMP preserves actual resources without a DX environment-role assumption.
aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
theorem fullImage_native_jump_cache_view_events (queued : Bool) {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {site target limit reserve : Nat} {cache : Word}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageExecutionPre image semantic (SectorLisp.X86.setReg before.bus.machine.arch .bp cache) limit reserve)
    (loaded : NativeGcRelativeJumpLoaded image before.bus.machine.arch site target)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+3≤65536)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xe9] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ final event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch (BitVec.ofNat 16 target) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.flags=before.bus.machine.arch.flags ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve ∧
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
  have common : FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp cache) limit reserve :=
    pre.readonly_control memory segments (congrArg (fun regs : SectorLisp.X86.Reg→Word => fun reg => if reg=SectorLisp.X86.Reg.bp then cache else regs reg) regs)
      (congrArg (fun flags : Flags => flags.direction) flags)
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have quiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨world.trans memory.symm,inputs,queueEq,cursorEq.trans ipEq.symm,owner.trans ready.owner,running,
      by rw [inputs];exact ready.noReset,reset.trans ready.previousReset,phase.trans ready.boundary,idle.trans ready.idle,
      ack.trans ready.acknowledge,unlocked,nmi.trans ready.noNmi,by rw [inputs];exact ready.noIntr,by rw [flags];exact ready.noTrap,
      fullImageNearJump_returned_noGrant profiles displacement before ready.unlocked ready.noGrant,
      fullImageNearJump_returned_decision profiles displacement before ready.noNmi ready.noIntr ready.noTrap⟩
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [arch]
    exact fullImage_native_jump_target_cpu loaded cs bound entry
  exact ⟨final,_,run,cpu,core,arch,regs,memory,segments,flags,common,words,quiet⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_native_jump_cache_view_events
