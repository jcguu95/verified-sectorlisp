import SlispCompiler.Correctness.FullImageNativeSourceHeaderCpuRoutes
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Actual source-header near-jump bus execution, for success and reject slots.
Compiler provenance supplies both decoded jumps. Fresh or queued opcode input
is explicit; the taken near jump flushes the queue at the genuine target. -/
theorem fullCompile_native_source_near_jump_bios_events (rejectRoute queued : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (found : lookupLabel image.labels (1000+node)=.ok site)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (site+(if rejectRoute then 15 else 12)))
    (queue : before.bus.machine.prefetch.bytes=if queued then [0xe9] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if rejectRoute then 15 else 12)+(if queued then 1 else 0)))
    (oddQueued : queued=true → (site+(if rejectRoute then 15 else 12))%2=1)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ head tail reject final events,
      image.initialHeap.toList[node]?=some (head,tail) ∧ lookupLabel image.labels (10000+node)=.ok reject ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (if rejectRoute then reject else site+18) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧ DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨head,tail,reject,cell,rejectFound,bound,skip,rejected⟩ :=
    fullCompile_native_source_near_jumps_loaded compiled nodeBound pre.nativeCode found
  have block : NativeGcRelativeJumpLoaded image before.bus.machine.arch (site+(if rejectRoute then 15 else 12))
      (if rejectRoute then reject else site+18) := by cases rejectRoute <;> assumption
  have jumpBound : site+(if rejectRoute then 15 else 12)+3≤65536 := by cases rejectRoute <;> simp_all <;> omega
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,events,run,core,ip,fresh,cursor,frame⟩ := fullImage_native_jump_event_execution queued profiles haltProfile waitProfile
    block pre.codeSegment fixed jumpBound entry queue next oddQueued ready.owner platform ready.world ready.running ready.noReset ready.previousReset
    ready.boundary ready.idle ready.acknowledge ready.decision ready.unlocked ready.noGrant ready.noNmi ready.noIntr ready.noTrap
  have cpu := fullImageConsCpu_single_restrict (fullImage_native_jump_target_cpu block pre.codeSegment jumpBound entry) core
  have bios := SectorLisp.X86.bios_execution_base_steps cpu world
  have common := pre.readonly_register_frame frame.memory frame.segments (congrFun frame.regs .cx) (congrFun frame.regs .bp)
    (congrFun frame.regs .sp) (congrFun frame.regs .bx) (congrFun frame.regs .dx) (congrArg (fun f => f.direction) frame.flags)
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [frame.memory];exact data i byte member
  have quiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨frame.world.trans frame.memory.symm,frame.inputs,fresh,cursor,frame.owner.trans ready.owner,frame.running,
      (congrArg (fun x => x.reset) frame.inputs).trans ready.noReset,frame.reset.trans ready.previousReset,
      frame.phase.trans ready.boundary,frame.idle.trans ready.idle,frame.ack.trans ready.acknowledge,frame.unlocked,
      frame.nmi.trans ready.noNmi,(congrArg (fun x => x.intr) frame.inputs).trans ready.noIntr,
      (congrArg (fun f => f.trap) frame.flags).trans ready.noTrap,frame.grant,frame.decision⟩
  exact ⟨head,tail,reject,final,events,cell,rejectFound,run,cpu,core,bios,ip,common,loaded,frame.stackWord,quiet⟩
end SlispCompiler.Correctness
