import SlispCompiler.Correctness.FullImageEvlisConsPopCode
import SlispCompiler.Correctness.FullImageFreshPopDiEvents
import SlispCompiler.Correctness.FullImagePopDiRestoreResources
import SlispCompiler.Correctness.FullImageEvalGuardCpuSteps
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Actual odd239 POP DI recovers the saved head and releases two reserve bytes; its fresh fetch reaches patched240 with an empty queue. -/
theorem fullCompile_evlis_cons_pop_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=239)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImageFreshPopDiReturned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageFreshPopDiReturned profiles before).bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch (fullImageFreshPopDiReturned profiles before).bus.machine.arch biosWorld biosWorld [] ∧
      FullImageCallPre image semantic (fullImageFreshPopDiReturned profiles before).bus.machine.arch limit (reserve+2) localEnvironment ∧
      DataBytesLoaded image (fullImageFreshPopDiReturned profiles before).bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord (fullImageFreshPopDiReturned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before (fullImageFreshPopDiReturned profiles before) := by
  have window := fullCompile_evlisConsPop_originalWindow compiled pre.runtimeWrites
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x5f := by
    rw [fullImageRetCodeAddress,quiet.cursor,entry,pre.codeSegment];exact window 0 (by decide)
  have run := fullImage_fresh_pop_di_event_step profiles haltProfile waitProfile quiet.queue opcode quiet.owner platform quiet.world quiet.running
    quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have core := fullImage_fresh_pop_di_returned_core profiles before quiet.cursor opcode
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch=95::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat::_=_
    have zero : before.bus.machine.arch.ip+0=before.bus.machine.arch.ip := BitVec.add_zero _
    have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x5f := by
      simpa only [fullImageRetCodeAddress,quiet.cursor] using opcode
    rw [zero,byte];rfl
  have decoded : SectorLisp.X86.RuntimeCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=some (.base (.base (.core (.pop .di))),1) := by rw [fetched];rfl
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch (fullImageFreshPopDiReturned profiles before).bus.machine.arch biosWorld biosWorld [] :=
    .cpu (SectorLisp.X86.ArchitectureCore.base_step_restrict decoded core) (.zero _ biosWorld)
  have aligned : (PrefetchBus.target before.bus.machine).aligned=false := by
    rw [PrefetchBus.target,quiet.cursor,entry,pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide
  have queue : (fullImageFreshPopDiReturned profiles before).bus.machine.prefetch.bytes=[] := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=[];simp [fullImageRetFreshConsumed,aligned]
  have cursor : (fullImageFreshPopDiReturned profiles before).bus.machine.prefetch.nextOffset=240 := by
    change (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset=240;simp [fullImageRetFreshConsumed,aligned,quiet.cursor,entry]
  have ip : (fullImageFreshPopDiReturned profiles before).bus.machine.arch.ip=240 := by change before.bus.machine.arch.ip+1=240;rw [entry];rfl
  have resumed : FullImageGcRecursiveEventQuiet before (fullImageFreshPopDiReturned profiles before) :=
    ⟨rfl,rfl,queue,cursor.trans ip.symm,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
      quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_fresh_pop_di_returned_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImage_fresh_pop_di_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  exact ⟨_,run,core,bios,pre.pop_di_restore upper,data,by intro offset;rfl,resumed⟩
end SlispCompiler.Correctness
