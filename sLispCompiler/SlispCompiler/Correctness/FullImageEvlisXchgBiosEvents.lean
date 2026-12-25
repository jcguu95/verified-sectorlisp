import SlispCompiler.Correctness.FullImageEvlisReturnCode
import SlispCompiler.Correctness.FullImageEvalGuardCpuSteps
import SlispCompiler.Correctness.FullImageNativeEventReady
import SlispCompiler.Correctness.FullImageXchgFreshEvents
import SlispCompiler.Correctness.FullImageReadonlyRegisterFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Real source opcode at249, actual RAM/event/Core/BIOS successor and common resources. -/
theorem fullCompile_evlis_xchg_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=249)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImageXchgFreshReturned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageXchgFreshReturned profiles before).bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch (fullImageXchgFreshReturned profiles before).bus.machine.arch biosWorld biosWorld [] ∧
      FullImageCallPre image semantic (fullImageXchgFreshReturned profiles before).bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image (fullImageXchgFreshReturned profiles before).bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord (fullImageXchgFreshReturned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before (fullImageXchgFreshReturned profiles before) := by
  have window := fullCompile_evlisReturn_originalWindow compiled pre.runtimeWrites
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x97 := by
    unfold fullImageRetCodeAddress
    rw [quiet.cursor,entry,pre.codeSegment]
    exact window 0 (by decide)
  have run := fullImage_xchg_fresh_event_step profiles haltProfile waitProfile quiet.queue opcode quiet.owner platform quiet.world
    quiet.running quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision
  have core := fullImage_xchg_fresh_returned_core profiles before quiet.cursor opcode
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x97 := by
    simpa only [fullImageRetCodeAddress,quiet.cursor] using opcode
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch=151::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat::_=_
    have zero : before.bus.machine.arch.ip+0=before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,byte];rfl
  have decoded : SectorLisp.X86.RuntimeCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=
    some (.base (.base (.core (.xchgReg .ax .di))),1) := by rw [fetched];rfl
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch (fullImageXchgFreshReturned profiles before).bus.machine.arch biosWorld biosWorld [] :=
    .cpu (SectorLisp.X86.ArchitectureCore.base_step_restrict decoded core) (.zero _ biosWorld)
  have common : FullImageCallPre image semantic (fullImageXchgFreshReturned profiles before).bus.machine.arch limit reserve localEnvironment :=
    pre.readonly_register_frame rfl rfl rfl rfl rfl rfl rfl rfl
  have aligned : (PrefetchBus.target before.bus.machine).aligned=false := by
    change fullImageGcGuardCodeAligned before.bus.machine before.bus.machine.prefetch.nextOffset=false
    rw [quiet.cursor,entry]
    have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
      rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
    change fullImageGcGuardCodeAligned before.bus.machine (BitVec.ofNat 16 249)=false
    rw [fullImageCode_alignment before.bus.machine 249 fixed (by decide)];rfl
  have empty : (fullImageXchgFreshReturned profiles before).bus.machine.prefetch.bytes=[] := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=[]
    simp only [fullImageRetFreshConsumed,aligned,Bool.false_eq_true,↓reduceIte]
  have cursor : (fullImageXchgFreshReturned profiles before).bus.machine.prefetch.nextOffset=(fullImageXchgFreshReturned profiles before).bus.machine.arch.ip := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset=before.bus.machine.arch.ip+1
    simp only [fullImageRetFreshConsumed,aligned,Bool.false_eq_true,↓reduceIte,quiet.cursor]
  have finalQuiet : FullImageGcRecursiveEventQuiet before (fullImageXchgFreshReturned profiles before) :=
    ⟨rfl,rfl,empty,cursor,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,
      rfl,quiet.noNmi,quiet.noIntr,quiet.noTrap,
      fullImage_xchg_fresh_returned_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImage_xchg_fresh_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  exact ⟨_,run,core,bios,common,data,by intro offset;rfl,finalQuiet⟩
end SlispCompiler.Correctness
