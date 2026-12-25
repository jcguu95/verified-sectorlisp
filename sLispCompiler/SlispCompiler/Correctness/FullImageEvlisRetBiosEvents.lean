import SlispCompiler.Correctness.FullImageEvlisReturnCode
import SlispCompiler.Correctness.FullImageEvalGuardCpuSteps
import SlispCompiler.Correctness.FullImageNativeEventReady
import SlispCompiler.Correctness.FullImageGcReturnMoveEvents
import SlispCompiler.Correctness.FullImageReturnReserveResources
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Real source opcode at250, actual RAM/event/Core/BIOS successor and common resources. -/
theorem fullCompile_evlis_ret_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=250)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImageRetFreshReturned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageRetFreshReturned profiles before).bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch (fullImageRetFreshReturned profiles before).bus.machine.arch biosWorld biosWorld [] ∧
      FullImageCallPre image semantic (fullImageRetFreshReturned profiles before).bus.machine.arch limit (reserve+2) localEnvironment ∧
      DataBytesLoaded image (fullImageRetFreshReturned profiles before).bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord (fullImageRetFreshReturned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before (fullImageRetFreshReturned profiles before) := by
  have window := fullCompile_evlisReturn_originalWindow compiled pre.runtimeWrites
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0xc3 := by
    unfold fullImageRetCodeAddress
    rw [quiet.cursor,entry,pre.codeSegment]
    exact window 1 (by decide)
  have run := fullImage_ret_fresh_event_step profiles haltProfile waitProfile quiet.queue opcode quiet.owner platform quiet.world
    quiet.running quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have core := fullImage_ret_fresh_returned_core profiles before quiet.cursor opcode
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0xc3 := by
    simpa only [fullImageRetCodeAddress,quiet.cursor] using opcode
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch=195::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat::_=_
    have zero : before.bus.machine.arch.ip+0=before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,byte];rfl
  have decoded : SectorLisp.X86.RuntimeCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=
    some (.base (.base (.core (.ret))),1) := by rw [fetched];rfl
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch (fullImageRetFreshReturned profiles before).bus.machine.arch biosWorld biosWorld [] :=
    .cpu (SectorLisp.X86.ArchitectureCore.base_step_restrict decoded core) (.zero _ biosWorld)
  have common : FullImageCallPre image semantic (fullImageRetFreshReturned profiles before).bus.machine.arch limit (reserve+2) localEnvironment :=
    pre.return_control_restore rfl rfl rfl upper rfl
  have empty : (fullImageRetFreshReturned profiles before).bus.machine.prefetch.bytes=[] := rfl
  have cursor : (fullImageRetFreshReturned profiles before).bus.machine.prefetch.nextOffset=(fullImageRetFreshReturned profiles before).bus.machine.arch.ip := rfl
  have finalQuiet : FullImageGcRecursiveEventQuiet before (fullImageRetFreshReturned profiles before) :=
    ⟨rfl,rfl,empty,cursor,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,
      rfl,quiet.noNmi,quiet.noIntr,quiet.noTrap,
      fullImageRetFreshReturned_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImageRetFreshReturned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  exact ⟨_,run,core,bios,common,data,by intro offset;rfl,finalQuiet⟩
end SlispCompiler.Correctness
