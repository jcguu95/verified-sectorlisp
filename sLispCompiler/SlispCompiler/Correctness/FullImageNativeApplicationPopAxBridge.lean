import SlispCompiler.Correctness.FullImageQueuedPopAxEvents
import SlispCompiler.Correctness.FullImageNativeApplicationPushQueue
import SlispCompiler.Correctness.FullImagePairlisRoundResources
import SlispCompiler.Correctness.FullImageConsCpuCertificates
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- Actual POP AX reads SS:SP, restores SP+2, and retains the RAM successor.
Aided by Muse Spark and Codex. -/
def fullImageNativeApplicationPopAxReturned (queued : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  if queued then fullImageQueuedPopAxReturned profiles before else fullImageFreshPopAxReturned profiles before

theorem fullImage_native_application_pop_ax_arch (queued : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageNativeApplicationPopAxReturned queued profiles before).bus.machine.arch=
      fullImageFreshPopAxArch before.bus.machine.arch := by
  cases queued <;> rfl

theorem fullImage_native_application_pop_ax_prefetch (queued : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageNativeApplicationPopAxReturned queued profiles before).bus.machine.prefetch=
      (fullImageNativeApplicationPushConsumed queued before.bus.machine).prefetch := by
  cases queued <;> rfl

theorem fullImage_native_application_pop_ax_resources {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {st : ArchitecturalState} {limit reserve : Nat} {localEnvironment : Ptr}
    (pre : FullImageCallPre image semantic st limit reserve localEnvironment)
    (upper : (st.regs .sp).toNat+3<32768) :
    FullImageCallPre image semantic (fullImageFreshPopAxArch st) limit reserve localEnvironment := by
  have sp : ((fullImageFreshPopAxArch st).regs .sp).toNat=(st.regs .sp).toNat+2 := by
    change (st.regs .sp+(2 : Word)).toNat=_
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 by decide]
    omega
  have room : SectorLisp.X86.RuntimeStackRoom semantic (fullImageFreshPopAxArch st) limit reserve := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp];have := pre.room.lower;omega
    · rw [sp];omega
    · rw [sp];have := pre.room.spare;omega
    · intro symbol p q found;rw [sp];have := pre.room.atomic symbol p q found;omega
  exact pre.argument_room_frame rfl rfl rfl rfl rfl rfl pre.environmentWord pre.environmentBound room

theorem fullImage_native_application_pop_ax_cpu {st : ArchitecturalState}
    (opcode : st.memory (SectorLisp.X86.physical (st.segments .cs) st.ip)=0x58) :
    SectorLisp.X86.RuntimeCore.Step st (fullImageFreshPopAxArch st) := by
  have fetched : SectorLisp.X86.fetch st=88::(SectorLisp.X86.fetch st).drop 1 := by
    change (st.memory (SectorLisp.X86.physical (st.segments .cs) (st.ip+0))).toNat::_=_
    have zero : st.ip+0=st.ip := BitVec.add_zero _
    rw [zero,opcode];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch st)=
      some (.base (.base (.base (.core (.pop .ax)))),1) := by rw [fetched];rfl
  exact fullImageCons_base_cpu decoded

theorem fullImage_native_application_pop_ax_ready (queued : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (ready : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageNativeApplicationPopAxReturned queued profiles before) := by
  cases queued with
    | false =>
      have control := fullImage_fresh_pop_ax_returned_control profiles before
      have frame := fullImage_fresh_pop_ax_returned_frame profiles before
      exact ⟨rfl,rfl,control.1.trans ready.owner,control.2.1,ready.noReset,control.2.2.1.trans ready.previousReset,
        control.2.2.2.1.trans ready.boundary,control.2.2.2.2.1.trans ready.idle,control.2.2.2.2.2.1.trans ready.acknowledge,
        control.2.2.2.2.2.2.1,control.2.2.2.2.2.2.2.trans ready.noNmi,ready.noIntr,
        (congrArg (fun flags => flags.trap) frame.2.2.2.2.2.2.1).trans ready.noTrap,
        fullImage_fresh_pop_ax_returned_noGrant profiles before ready.unlocked ready.noGrant,
        fullImage_fresh_pop_ax_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
    | true =>
      have control := fullImage_queued_pop_ax_returned_control profiles before
      have frame := fullImage_queued_pop_ax_returned_frame profiles before
      exact ⟨rfl,rfl,control.1.trans ready.owner,control.2.1,ready.noReset,control.2.2.1.trans ready.previousReset,
        control.2.2.2.1.trans ready.boundary,control.2.2.2.2.1.trans ready.idle,control.2.2.2.2.2.1.trans ready.acknowledge,
        control.2.2.2.2.2.2.1,control.2.2.2.2.2.2.2.trans ready.noNmi,ready.noIntr,
        (congrArg (fun flags => flags.trap) frame.2.2.2.2.2.2.1).trans ready.noTrap,
        fullImage_queued_pop_ax_returned_noGrant profiles before ready.unlocked ready.noGrant,
        fullImage_queued_pop_ax_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩

theorem fullImage_native_application_pop_ax_event_step (queued : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
      before.bus.machine.arch.ip)=0x58)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x58] else [])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if queued then 1 else 0))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ event,RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event
      (.ordinary (fullImageNativeApplicationPopAxReturned queued profiles before)) := by
  cases queued with
  | false =>
    have cursor : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip := by simpa using next
    have byte : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x58 := by
      simpa only [fullImageRetCodeAddress,cursor] using opcode
    exact ⟨_,fullImage_fresh_pop_ax_event_step profiles haltProfile waitProfile queue byte ready.owner platform ready.world
      ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant⟩
  | true =>
    exact ⟨_,fullImage_queued_pop_ax_event_step profiles haltProfile waitProfile queue ready.owner platform ready.world
      ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant⟩

theorem fullImage_native_application_pop_ax_returned_queue (queued : Bool) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (site : Nat) (successor : Byte)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+2≤65536)
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1)
    (nextByte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 (site+1)))=successor) :
    (fullImageNativeApplicationPopAxReturned queued profiles before).bus.machine.prefetch.bytes=
      (if site%2=0 then [successor] else []) ∧
    (fullImageNativeApplicationPopAxReturned queued profiles before).bus.machine.prefetch.nextOffset=
      BitVec.ofNat 16 (site+1+(if site%2=0 then 1 else 0)) := by
  rw [fullImage_native_application_pop_ax_prefetch]
  exact fullImage_native_application_push_queue queued before.bus.machine site successor fixed bound next oddQueued nextByte

theorem fullImage_native_application_pop_ax_bios_events (queued : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x58)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x58] else [])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if queued then 1 else 0))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event
        (.ordinary (fullImageNativeApplicationPopAxReturned queued profiles before)) ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch
        (fullImageNativeApplicationPopAxReturned queued profiles before).bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch
        (fullImageNativeApplicationPopAxReturned queued profiles before).bus.machine.arch world world [] ∧
      FullImageCallPre image semantic (fullImageNativeApplicationPopAxReturned queued profiles before).bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image (fullImageNativeApplicationPopAxReturned queued profiles before).bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord (fullImageNativeApplicationPopAxReturned queued profiles before).bus.machine.arch .ss offset=
        SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before (fullImageNativeApplicationPopAxReturned queued profiles before) := by
  let final := fullImageNativeApplicationPopAxReturned queued profiles before
  have arch := fullImage_native_application_pop_ax_arch queued profiles before
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [arch];exact fullImage_native_application_pop_ax_cpu opcode
  obtain ⟨event,run⟩ := fullImage_native_application_pop_ax_event_step queued profiles haltProfile waitProfile opcode queue next platform ready
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment := by
    rw [arch];exact fullImage_native_application_pop_ax_resources pre upper
  have finalData : DataBytesLoaded image final.bus.machine.arch := by
    intro i byte member;rw [arch];exact data i byte member
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [arch];rfl
  exact ⟨event,run,cpu,.cpu cpu (.zero _ world),common,finalData,words,
    fullImage_native_application_pop_ax_ready queued profiles before ready⟩
end SlispCompiler.Correctness
