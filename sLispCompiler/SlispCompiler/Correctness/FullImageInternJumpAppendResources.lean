import SlispCompiler.Correctness.FullImageNativeJumpCpuEvents
import SlispCompiler.Correctness.FullImageInternAppendResources
import SlispCompiler.Correctness.FullImageNativeEventReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Relocated E9 execution retains the saved-frontier Intern search contract.
Aided by Muse Spark and Codex. -/
theorem fullImage_intern_jump_append_resources (queued : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {site target scratch limit reserve : Nat}
    {frontier atom keyboardCursor : Word} {token : List Byte} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageInternAppendResources image semantic before.bus.machine.arch frontier atom limit reserve)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (tokenRep : SectorLisp.X86.ScratchTokenRep before.bus.machine.arch scratch token)
    (loaded : NativeGcRelativeJumpLoaded image before.bus.machine.arch site target)
    (bound : site+3≤65536) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xe9] else [])
    (cursor : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 target ∧ FullImageNativeJumpFrame before final ∧
      FullImageInternAppendResources image semantic final.bus.machine.arch frontier atom limit reserve ∧
      SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment := pre.projection.codeSegment
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,events,run,core,ip,fresh,cursor,frame⟩ := fullImage_native_jump_event_execution queued profiles haltProfile waitProfile
    loaded cs fixed bound entry queue cursor oddQueued ready.owner platform ready.world ready.running ready.noReset ready.previousReset
    ready.boundary ready.idle ready.acknowledge ready.decision ready.unlocked ready.noGrant ready.noNmi ready.noIntr ready.noTrap
  have cpu := fullImageConsCpu_single_restrict (fullImage_native_jump_target_cpu loaded cs bound entry) core
  have bios := SectorLisp.X86.bios_execution_base_steps cpu world
  have resources := pre.readonly_frame compiled frame.memory frame.segments (congrFun frame.regs .bp) (congrFun frame.regs .sp)
    (congrFun frame.regs .bx) (congrArg (fun f => f.direction) frame.flags)
  have tokenPost : SectorLisp.X86.ScratchTokenRep final.bus.machine.arch scratch token := by
    refine ⟨tokenRep.bound,tokenRep.nonzero,?_,?_⟩
    · intro i inside;rw [frame.memory,frame.segments];exact tokenRep.bytes i inside
    · rw [frame.memory,frame.segments];exact tokenRep.terminator
  have quiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨frame.world.trans frame.memory.symm,frame.inputs,fresh,cursor,frame.owner.trans ready.owner,frame.running,
      (congrArg (fun x => x.reset) frame.inputs).trans ready.noReset,frame.reset.trans ready.previousReset,
      frame.phase.trans ready.boundary,frame.idle.trans ready.idle,frame.ack.trans ready.acknowledge,frame.unlocked,
      frame.nmi.trans ready.noNmi,(congrArg (fun x => x.intr) frame.inputs).trans ready.noIntr,
      (congrArg (fun f => f.trap) frame.flags).trans ready.noTrap,frame.grant,frame.decision⟩
  exact ⟨final,events,run,cpu,core,bios,ip,frame,resources,tokenPost,quiet,keyboard.memory_frame frame.memory⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_intern_jump_append_resources
