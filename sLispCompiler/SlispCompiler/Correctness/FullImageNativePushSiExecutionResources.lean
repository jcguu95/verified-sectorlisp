import SlispCompiler.Correctness.FullImageQueuedPushSiEvents
import SlispCompiler.Correctness.FullImageFreshPushSiEvents
import SlispCompiler.Correctness.FullImageRegisterPushExecutionResources
import SlispCompiler.Correctness.FullImageNativeEventReady
import SlispCompiler.Correctness.FullImageConsCpuCertificates
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Actual fresh/queued PUSH SI with full resources; aided by Muse Spark and Codex. -/
def fullImageNativePushSiReturned (queued : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  if queued then fullImageQueuedPushSiReturned profiles before else fullImageFreshPushSiReturned profiles before

theorem fullImage_native_push_si_execution_resources (queued : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (covered : 2+childReserve≤reserve)
    (opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x56)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x56] else [])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if queued then 1 else 0))
    (platform : environment.platform=OperandBus.ramPlatform)
    (ready : FullImageNativeEventReady before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event
        (.ordinary (fullImageNativePushSiReturned queued profiles before)) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch (fullImageNativePushSiReturned queued profiles before).bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageNativePushSiReturned queued profiles before).bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch (fullImageNativePushSiReturned queued profiles before).bus.machine.arch world world [] ∧
      (fullImageNativePushSiReturned queued profiles before).bus.machine.arch=SectorLisp.X86.execute (.push (.reg .si)) 1 before.bus.machine.arch ∧
      FullImageExecutionPre image semantic (fullImageNativePushSiReturned queued profiles before).bus.machine.arch limit childReserve ∧
      FullImageNativeEventReady before (fullImageNativePushSiReturned queued profiles before) := by
  have fetched : (SectorLisp.X86.fetch before.bus.machine.arch).take 1=[0x56] := by
    unfold SectorLisp.X86.fetch
    rw [←List.map_take,show (List.range 6).take 1=[0] by decide]
    change [(before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
      (before.bus.machine.arch.ip+(0#16)))).toNat]=[86]
    rw [BitVec.add_zero,opcode];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([0x56]++(SectorLisp.X86.fetch before.bus.machine.arch).drop 1)=
      some (.base (.base (.base (.core (.push (.reg .si))))),1) := rfl
  rw [←fetched,List.take_append_drop] at decoded
  have arch : (fullImageNativePushSiReturned queued profiles before).bus.machine.arch=
      SectorLisp.X86.execute (.push (.reg .si)) 1 before.bus.machine.arch := by cases queued <;> rfl
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
      (fullImageNativePushSiReturned queued profiles before).bus.machine.arch := by
    rw [arch];exact fullImageCons_base_cpu decoded
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageNativePushSiReturned queued profiles before).bus.machine.arch := by
    rw [arch];exact ⟨_,1,decoded,.base false _ _ _⟩
  have resources : FullImageExecutionPre image semantic
      (fullImageNativePushSiReturned queued profiles before).bus.machine.arch limit childReserve := by
    rw [arch];exact fullImage_register_push_execution_resources .si (by decide) compiled pre covered
  cases queued
  · simp only [Bool.false_eq_true,↓reduceIte] at queue next
    have nextIP : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip := next.trans (BitVec.add_zero _)
    have actual : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x56 := by
      rw [fullImageRetCodeAddress,nextIP];exact opcode
    have run := fullImage_fresh_push_si_event_step profiles haltProfile waitProfile queue actual ready.owner platform
      ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
    obtain ⟨bytes,cursor,sp,si,segments,memory,flags,ip⟩ := fullImage_fresh_push_si_returned_frame profiles before
    obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_fresh_push_si_returned_control profiles before
    have quiet : FullImageNativeEventReady before (fullImageNativePushSiReturned false profiles before) :=
      ⟨rfl,rfl,owner.trans ready.owner,running,ready.noReset,reset.trans ready.previousReset,
        phase.trans ready.boundary,idle.trans ready.idle,ack.trans ready.acknowledge,unlocked,
        nmi.trans ready.noNmi,ready.noIntr,(congrArg (fun f => f.trap) flags).trans ready.noTrap,
        fullImage_fresh_push_si_returned_noGrant profiles before ready.unlocked ready.noGrant,
        fullImage_fresh_push_si_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
    exact ⟨_,run,cpu,core,.cpu cpu (.zero _ world),arch,resources,quiet⟩
  · simp only [↓reduceIte] at queue next
    have run := fullImage_queued_push_si_event_step profiles haltProfile waitProfile queue ready.owner platform
      ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant
    obtain ⟨bytes,cursor,sp,si,segments,memory,flags,ip⟩ := fullImage_queued_push_si_returned_frame profiles before
    obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_queued_push_si_returned_control profiles before
    have quiet : FullImageNativeEventReady before (fullImageNativePushSiReturned true profiles before) :=
      ⟨rfl,rfl,owner.trans ready.owner,running,ready.noReset,reset.trans ready.previousReset,
        phase.trans ready.boundary,idle.trans ready.idle,ack.trans ready.acknowledge,unlocked,
        nmi.trans ready.noNmi,ready.noIntr,(congrArg (fun f => f.trap) flags).trans ready.noTrap,
        fullImage_queued_push_si_returned_noGrant profiles before ready.unlocked ready.noGrant,
        fullImage_queued_push_si_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
    exact ⟨_,run,cpu,core,.cpu cpu (.zero _ world),arch,resources,quiet⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_native_push_si_execution_resources
