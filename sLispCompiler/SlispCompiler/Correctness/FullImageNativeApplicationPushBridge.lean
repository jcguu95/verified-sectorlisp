import SlispCompiler.Correctness.FullImageApplicationPush3BiosEvents
import SlispCompiler.Correctness.FullImageFreshPushAxEvents
import SlispCompiler.Correctness.FullImageQueuedPushDxEvents
import SlispCompiler.Correctness.FullImageQueuedPushCxEvents
import SlispCompiler.Correctness.FullImageNativeEventReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- Exhaustive actual native application PUSH opcodes, with fresh or queued
prefetch and the same real stack-write/retirement execution.
Aided by Muse Spark and Codex. -/
inductive NativeApplicationPushKind where
  | dx | cx | ax

def NativeApplicationPushKind.register : NativeApplicationPushKind → SectorLisp.X86.Reg
  | .dx => .dx | .cx => .cx | .ax => .ax

def NativeApplicationPushKind.opcode : NativeApplicationPushKind → Byte
  | .dx => 0x52 | .cx => 0x51 | .ax => 0x50

def fullImageNativeApplicationPushConsumed (queued : Bool) (machine : Machine) : Machine :=
  if queued then Prefetch.consume machine [] .firstByte else fullImageRetFreshConsumed machine

def fullImageNativeApplicationPushReturned (kind : NativeApplicationPushKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  match kind,queued with
  | .dx,false => fullImageFreshPushDxReturned profiles before
  | .dx,true => fullImageQueuedPushDxReturned profiles before
  | .cx,false => fullImageFreshPushCxReturned profiles before
  | .cx,true => fullImageQueuedPushCxReturned profiles before
  | .ax,false => fullImageFreshPushAxReturned profiles before
  | .ax,true => fullImageQueuedPushAxReturned profiles before

theorem fullImage_native_application_push_arch (kind : NativeApplicationPushKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageNativeApplicationPushReturned kind queued profiles before).bus.machine.arch=
      SectorLisp.X86.execute (.push (.reg kind.register)) 1 before.bus.machine.arch := by
  cases kind <;> cases queued <;> rfl

theorem fullImage_native_application_push_prefetch (kind : NativeApplicationPushKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageNativeApplicationPushReturned kind queued profiles before).bus.machine.prefetch=
      (fullImageNativeApplicationPushConsumed queued before.bus.machine).prefetch := by
  cases kind <;> cases queued <;> rfl

theorem fullImage_native_application_push_ready (kind : NativeApplicationPushKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) (ready : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageNativeApplicationPushReturned kind queued profiles before) := by
  cases kind with
  | dx =>
    cases queued with
    | false =>
      have control := fullImage_fresh_push_dx_returned_control profiles before
      have frame := fullImage_fresh_push_dx_returned_frame profiles before
      exact ⟨rfl,rfl,control.1.trans ready.owner,control.2.1,ready.noReset,control.2.2.1.trans ready.previousReset,
        control.2.2.2.1.trans ready.boundary,control.2.2.2.2.1.trans ready.idle,control.2.2.2.2.2.1.trans ready.acknowledge,
        control.2.2.2.2.2.2.1,control.2.2.2.2.2.2.2.trans ready.noNmi,ready.noIntr,
        (congrArg (fun flags => flags.trap) frame.2.2.2.2.2.2.1).trans ready.noTrap,
        fullImage_fresh_push_dx_returned_noGrant profiles before ready.unlocked ready.noGrant,
        fullImage_fresh_push_dx_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
    | true =>
      have control := fullImage_queued_push_dx_returned_control profiles before
      have frame := fullImage_queued_push_dx_returned_frame profiles before
      exact ⟨rfl,rfl,control.1.trans ready.owner,control.2.1,ready.noReset,control.2.2.1.trans ready.previousReset,
        control.2.2.2.1.trans ready.boundary,control.2.2.2.2.1.trans ready.idle,control.2.2.2.2.2.1.trans ready.acknowledge,
        control.2.2.2.2.2.2.1,control.2.2.2.2.2.2.2.trans ready.noNmi,ready.noIntr,
        (congrArg (fun flags => flags.trap) frame.2.2.2.2.2.2.1).trans ready.noTrap,
        fullImage_queued_push_dx_returned_noGrant profiles before ready.unlocked ready.noGrant,
        fullImage_queued_push_dx_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
  | cx =>
    cases queued with
    | false =>
      have control := fullImage_fresh_push_cx_returned_control profiles before
      have frame := fullImage_fresh_push_cx_returned_frame profiles before
      exact ⟨rfl,rfl,control.1.trans ready.owner,control.2.1,ready.noReset,control.2.2.1.trans ready.previousReset,
        control.2.2.2.1.trans ready.boundary,control.2.2.2.2.1.trans ready.idle,control.2.2.2.2.2.1.trans ready.acknowledge,
        control.2.2.2.2.2.2.1,control.2.2.2.2.2.2.2.trans ready.noNmi,ready.noIntr,
        (congrArg (fun flags => flags.trap) frame.2.2.2.2.2.2.1).trans ready.noTrap,
        fullImage_fresh_push_cx_returned_noGrant profiles before ready.unlocked ready.noGrant,
        fullImage_fresh_push_cx_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
    | true =>
      have control := fullImage_queued_push_cx_returned_control profiles before
      have frame := fullImage_queued_push_cx_returned_frame profiles before
      exact ⟨rfl,rfl,control.1.trans ready.owner,control.2.1,ready.noReset,control.2.2.1.trans ready.previousReset,
        control.2.2.2.1.trans ready.boundary,control.2.2.2.2.1.trans ready.idle,control.2.2.2.2.2.1.trans ready.acknowledge,
        control.2.2.2.2.2.2.1,control.2.2.2.2.2.2.2.trans ready.noNmi,ready.noIntr,
        (congrArg (fun flags => flags.trap) frame.2.2.2.2.2.2.1).trans ready.noTrap,
        fullImage_queued_push_cx_returned_noGrant profiles before ready.unlocked ready.noGrant,
        fullImage_queued_push_cx_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
  | ax =>
    cases queued with
    | false =>
      have control := fullImage_fresh_push_ax_returned_control profiles before
      have frame := fullImage_fresh_push_ax_returned_frame profiles before
      exact ⟨rfl,rfl,control.1.trans ready.owner,control.2.1,ready.noReset,control.2.2.1.trans ready.previousReset,
        control.2.2.2.1.trans ready.boundary,control.2.2.2.2.1.trans ready.idle,control.2.2.2.2.2.1.trans ready.acknowledge,
        control.2.2.2.2.2.2.1,control.2.2.2.2.2.2.2.trans ready.noNmi,ready.noIntr,
        (congrArg (fun flags => flags.trap) frame.2.2.2.2.2.2.1).trans ready.noTrap,
        fullImage_fresh_push_ax_returned_noGrant profiles before ready.unlocked ready.noGrant,
        fullImage_fresh_push_ax_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩
    | true =>
      have control := fullImage_queued_push_ax_returned_control profiles before
      have frame := fullImage_queued_push_ax_returned_frame profiles before
      exact ⟨rfl,rfl,control.1.trans ready.owner,control.2.1,ready.noReset,control.2.2.1.trans ready.previousReset,
        control.2.2.2.1.trans ready.boundary,control.2.2.2.2.1.trans ready.idle,control.2.2.2.2.2.1.trans ready.acknowledge,
        control.2.2.2.2.2.2.1,control.2.2.2.2.2.2.2.trans ready.noNmi,ready.noIntr,
        (congrArg (fun flags => flags.trap) frame.2.2.2.2.2.2.1).trans ready.noTrap,
        fullImage_queued_push_ax_returned_noGrant profiles before ready.unlocked ready.noGrant,
        fullImage_queued_push_ax_returned_decision profiles before ready.noNmi ready.noIntr ready.noTrap⟩

theorem fullImage_native_application_push_event_step (kind : NativeApplicationPushKind) (queued : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=kind.opcode)
    (queue : before.bus.machine.prefetch.bytes=if queued then [kind.opcode] else [])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if queued then 1 else 0))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ event,RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event
      (.ordinary (fullImageNativeApplicationPushReturned kind queued profiles before)) := by
  cases kind with
  | dx =>
    cases queued with
    | false =>
      have cursor : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip := by simpa using next
      have byte : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=NativeApplicationPushKind.opcode .dx := by
        simpa only [fullImageRetCodeAddress,cursor] using opcode
      exact ⟨_,fullImage_fresh_push_dx_event_step profiles haltProfile waitProfile queue byte ready.owner platform ready.world
        ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant⟩
    | true =>
      exact ⟨_,fullImage_queued_push_dx_event_step profiles haltProfile waitProfile queue ready.owner platform ready.world
        ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant⟩
  | cx =>
    cases queued with
    | false =>
      have cursor : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip := by simpa using next
      have byte : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=NativeApplicationPushKind.opcode .cx := by
        simpa only [fullImageRetCodeAddress,cursor] using opcode
      exact ⟨_,fullImage_fresh_push_cx_event_step profiles haltProfile waitProfile queue byte ready.owner platform ready.world
        ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant⟩
    | true =>
      exact ⟨_,fullImage_queued_push_cx_event_step profiles haltProfile waitProfile queue ready.owner platform ready.world
        ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant⟩
  | ax =>
    cases queued with
    | false =>
      have cursor : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip := by simpa using next
      have byte : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=NativeApplicationPushKind.opcode .ax := by
        simpa only [fullImageRetCodeAddress,cursor] using opcode
      exact ⟨_,fullImage_fresh_push_ax_event_step profiles haltProfile waitProfile queue byte ready.owner platform ready.world
        ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant⟩
    | true =>
      exact ⟨_,fullImage_queued_push_ax_event_step profiles haltProfile waitProfile queue ready.owner platform ready.world
        ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision ready.noGrant⟩

theorem fullCompile_native_application_push_bios_events (kind : NativeApplicationPushKind) (queued : Bool)
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (nativeReserve : 15904≤reserve) (covered : 2+childReserve≤reserve)
    (opcode : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=kind.opcode)
    (queue : before.bus.machine.prefetch.bytes=if queued then [kind.opcode] else [])
    (next : before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+(if queued then 1 else 0))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImageNativeApplicationPushReturned kind queued profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageNativeApplicationPushReturned kind queued profiles before).bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch (fullImageNativeApplicationPushReturned kind queued profiles before).bus.machine.arch world world [] ∧
      FullImageCallPre image semantic (fullImageNativeApplicationPushReturned kind queued profiles before).bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image (fullImageNativeApplicationPushReturned kind queued profiles before).bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord (fullImageNativeApplicationPushReturned kind queued profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      SectorLisp.X86.loadWord (fullImageNativeApplicationPushReturned kind queued profiles before).bus.machine.arch .ss
        ((fullImageNativeApplicationPushReturned kind queued profiles before).bus.machine.arch.regs .sp)=before.bus.machine.arch.regs kind.register ∧
      FullImageNativeEventReady before (fullImageNativeApplicationPushReturned kind queued profiles before) := by
  let final := fullImageNativeApplicationPushReturned kind queued profiles before
  have arch := fullImage_native_application_push_arch kind queued profiles before
  have different : kind.register≠.sp := by cases kind <;> decide
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch := by
    rw [arch]
    cases kind
    · exact fullImage_application_push_dx_cpu opcode
    · exact fullImage_application_push_cx_cpu opcode
    · exact fullImage_application_push_ax_cpu opcode
  obtain ⟨event,run⟩ := fullImage_native_application_push_event_step kind queued profiles haltProfile waitProfile opcode queue next platform ready
  have common : FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment := by
    rw [arch];exact fullImage_register_push_resources kind.register different compiled pre covered
  have finalData : DataBytesLoaded image final.bus.machine.arch := by
    rw [arch];exact fullImage_application_push_data kind.register different compiled pre data (by have := pre.room.lower;omega)
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have words (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [arch];exact fullImage_register_push_caller_word kind.register different ss (by have := pre.room.lower;omega) pre.room.upper above bounded
  exact ⟨event,run,SectorLisp.X86.ArchitectureCore.base_step_lift cpu,.cpu cpu (.zero _ world),common,finalData,words,
    by rw [arch];exact fullImage_register_push_saved kind.register different _,fullImage_native_application_push_ready kind queued profiles before ready⟩
end SlispCompiler.Correctness
