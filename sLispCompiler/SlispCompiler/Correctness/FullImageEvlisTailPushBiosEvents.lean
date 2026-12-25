import SlispCompiler.Correctness.FullImageEvlisTailCode
import SlispCompiler.Correctness.FullImageQueuedPushAxEvents
import SlispCompiler.Correctness.FullImageRegisterPushResources
import SlispCompiler.Correctness.FullImageEvalGuardCpuSteps
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Actual235 queued PUSH AX saves the returned head value, consumes50 and
constructs the fresh236 CALL entry with real stack-write epochs. -/
theorem fullCompile_evlis_tail_push_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (covered : 2+childReserve≤reserve)
    (floor : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImagePairlisQueuedQuiet before before 0x50 235 236) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImageQueuedPushAxReturned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageQueuedPushAxReturned profiles before).bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch (fullImageQueuedPushAxReturned profiles before).bus.machine.arch biosWorld biosWorld [] ∧
      FullImageCallPre image semantic (fullImageQueuedPushAxReturned profiles before).bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image (fullImageQueuedPushAxReturned profiles before).bus.machine.arch ∧
      SectorLisp.X86.loadWord (fullImageQueuedPushAxReturned profiles before).bus.machine.arch .ss ((fullImageQueuedPushAxReturned profiles before).bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .ax ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord (fullImageQueuedPushAxReturned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before (fullImageQueuedPushAxReturned profiles before) := by
  have run := fullImage_queued_push_ax_event_step profiles haltProfile waitProfile quiet.queue quiet.owner platform quiet.world quiet.running
    quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageQueuedPushAxReturned profiles before).bus.machine.arch :=
    fullImageGcOriginal_core_step (instruction:=.push (.reg .ax)) (length:=1)
      ((fullCompile_evlisTail_originalWindow compiled pre.runtimeWrites).subwindow (skip:=1) (kept:=1) (by decide))
      pre.codeSegment quiet.entry (by decide) (by decide) (by intro suffix;cases suffix <;> rfl)
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x50 := by
    rw [quiet.entry,pre.codeSegment];exact fullCompile_evlisTail_originalWindow compiled pre.runtimeWrites 1 (by decide)
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch=80::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat::_=_
    have zero : before.bus.machine.arch.ip+0=before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,byte];rfl
  have decoded : SectorLisp.X86.RuntimeCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=some (.base (.base (.core (.push (.reg .ax)))),1) := by rw [fetched];rfl
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch (fullImageQueuedPushAxReturned profiles before).bus.machine.arch biosWorld biosWorld [] :=
    .cpu (SectorLisp.X86.ArchitectureCore.base_step_restrict decoded core) (.zero _ biosWorld)
  have common := fullImage_register_push_resources .ax (by decide) compiled pre covered
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have number : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 (by omega)
  have layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2) :=
    ⟨pre.representation.runtime.evaluation.heap.ds,ss,by rw [number];omega,by rw [number];have := pre.room.upper;omega⟩
  have loaded : DataBytesLoaded image (fullImageQueuedPushAxReturned profiles before).bus.machine.arch :=
    data.fullImage_stack_store compiled layout (by rw [number];omega)
  have saved : SectorLisp.X86.loadWord (fullImageQueuedPushAxReturned profiles before).bus.machine.arch .ss ((fullImageQueuedPushAxReturned profiles before).bus.machine.arch.regs .sp)=before.bus.machine.arch.regs .ax :=
    fullImage_register_push_saved .ax (by decide) _
  have ip : (fullImageQueuedPushAxReturned profiles before).bus.machine.arch.ip=236 := by change before.bus.machine.arch.ip+1=236;rw [quiet.entry];rfl
  have resumed : FullImageGcRecursiveEventQuiet before (fullImageQueuedPushAxReturned profiles before) :=
    ⟨rfl,rfl,rfl,quiet.cursor.trans ip.symm,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
      quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_queued_push_ax_returned_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImage_queued_push_ax_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  exact ⟨_,run,core,bios,common,loaded,saved,fun offset above bounded => fullImage_register_push_caller_word .ax (by decide) ss (by omega) pre.room.upper above bounded,resumed⟩
end SlispCompiler.Correctness
