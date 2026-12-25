import SlispCompiler.Correctness.FullImageEvconReturnCode
import SlispCompiler.Correctness.FullImagePairlisRoundResources
import SlispCompiler.Correctness.FullImageEvalGuardCpuSteps

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Actual POP397 reads savedclauses and an odd opcode refill leavesfresh398.
Both stackread alignments and POP-SP profiles are admitted,without invented queuebytes. -/
theorem fullCompile_evcon_restore_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=397)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=398 ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.di → reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  have window := fullCompile_evconReturn_originalWindow compiled pre.runtimeWrites
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x5f := by
    rw [fullImageRetCodeAddress,quiet.cursor,entry,pre.codeSegment];exact window 0 (by decide)
  have odd : (PrefetchBus.target before.bus.machine).aligned=false := by
    rw [PrefetchBus.target,quiet.cursor,entry,pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide
  let final := fullImageFreshPopDiReturned profiles before
  have run := fullImage_fresh_pop_di_event_step profiles haltProfile waitProfile quiet.queue opcode quiet.owner platform quiet.world quiet.running
    quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have core := fullImage_fresh_pop_di_returned_core profiles before quiet.cursor opcode
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip)=0x5f := by
    simpa only [fullImageRetCodeAddress,quiet.cursor] using opcode
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch=95::(SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat::_=_
    rw [show before.bus.machine.arch.ip+0=before.bus.machine.arch.ip by simp,byte];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch)=some (.base (.base (.base (.core (.pop .di)))),1) := by rw [fetched];rfl
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  have cpu : SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch :=
    ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded];rfl⟩
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment := fullImage_pairlis_pop_resources pre upper
  have queue : final.bus.machine.prefetch.bytes=[] := by change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=[];simp [fullImageRetFreshConsumed,odd]
  have cursor : final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip := by
    change before.bus.machine.prefetch.nextOffset+(if (PrefetchBus.target before.bus.machine).aligned then 2 else 1)=before.bus.machine.arch.ip+1
    rw [quiet.cursor,odd];rfl
  have ip : final.bus.machine.arch.ip=398 := by change before.bus.machine.arch.ip+1=398;rw [entry];rfl
  have resumed : FullImageGcRecursiveEventQuiet before final :=
    ⟨rfl,rfl,queue,cursor,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,
      quiet.noNmi,quiet.noIntr,quiet.noTrap,fullImage_fresh_pop_di_returned_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImage_fresh_pop_di_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  refine ⟨final,_,run,core,bios,ip,rfl,rfl,?_,common,data,fun _ => rfl,resumed⟩
  intro reg notDi notSp
  change (fullImageFreshPopDiArch before.bus.machine.arch).regs reg=_
  simp [fullImageFreshPopDiArch,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,notDi,notSp]

end SlispCompiler.Correctness
