import SlispCompiler.Correctness.FullImageReadListTail
import SlispCompiler.Correctness.FullImageNativeJumpContinuation
import SlispCompiler.Correctness.FullImageExecutionReadonlyFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual emitted native8+15 E9 to original GetList291, preserving the
   scanner's complete semantic/cache/world/caller frame.
   Aided by Muse Spark and Codex. -/
private theorem read8_tail_state_ext (a b : SectorLisp.X86.State)
    (regs : a.regs=b.regs) (segments : a.segments=b.segments)
    (ip : a.ip=b.ip) (flags : a.flags=b.flags) (memory : a.memory=b.memory) : a=b := by
  cases a;cases b;cases regs;cases segments;cases ip;cases flags;cases memory;rfl

theorem fullCompile_read8_list_tail_source_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {limit reserve target : Nat} {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (found : lookupLabel image.labels 8=.ok target)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (target+15))
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch 291 ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor ∧
      FullImageNativeJumpFrame before final ∧ FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨actual,actualFound,base,window⟩ := fullCompile_nativeReadListTailCode compiled
  have same : actual=target := by rw [found] at actualFound;exact (Except.ok.inj actualFound).symm
  subst actual
  have loaded : NativeGcRelativeJumpLoaded image before.bus.machine.arch (target+15) 291 := by
    apply nativeGcRelativeJumpLoaded_of_code (by omega) _ pre.nativeCode
    simpa only [Nat.add_assoc] using window
  have size := congrArg List.length window
  simp [relativeBytes,wordBytes] at size
  have codeBound := (fullCompile_loaderCertificate compiled).addresses.codeBound
  have bound : (target+15)+3≤65536 := by omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,events,run,core,ip,queue,cursor,frame⟩ :=
    fullImage_native_jump_event_execution false profiles haltProfile waitProfile loaded pre.codeSegment fixed bound entry
      quiet.queue (by simpa [entry] using quiet.cursor) (by simp) quiet.owner platform quiet.world quiet.running
      quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.unlocked
      quiet.noGrant quiet.noNmi quiet.noIntr quiet.noTrap
  have arch : final.bus.machine.arch=SectorLisp.X86.setIp before.bus.machine.arch 291 :=
    read8_tail_state_ext _ _ frame.regs frame.segments ip frame.flags frame.memory
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [arch];exact fullImage_native_jump_target_cpu loaded pre.codeSegment bound entry
  have common := pre.readonly_register_frame frame.memory frame.segments (congrFun frame.regs .cx)
    (congrFun frame.regs .bp) (congrFun frame.regs .sp) (congrFun frame.regs .bx) (congrArg (fun f => f.direction) frame.flags)
  have finalQuiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨frame.world.trans frame.memory.symm,frame.inputs,queue,cursor,frame.owner.trans quiet.owner,frame.running,
      (congrArg (fun x => x.reset) frame.inputs).trans quiet.noReset,frame.reset.trans quiet.previousReset,
      frame.phase.trans quiet.boundary,frame.idle.trans quiet.idle,frame.ack.trans quiet.acknowledge,frame.unlocked,
      frame.nmi.trans quiet.noNmi,(congrArg (fun x => x.intr) frame.inputs).trans quiet.noIntr,
      (congrArg (fun f => f.trap) frame.flags).trans quiet.noTrap,frame.grant,frame.decision⟩
  exact ⟨final,events,run,.succ cpu (.zero _),core,.cpu cpu (.zero _ world),arch,common,
    keyboard.memory_frame frame.memory,frame,finalQuiet⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read8_list_tail_source_events
