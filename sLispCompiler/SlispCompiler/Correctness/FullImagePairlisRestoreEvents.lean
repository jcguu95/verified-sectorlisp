import SlispCompiler.Correctness.FullImagePairlisEnvXchgFreshEvents
import SlispCompiler.Correctness.FullImagePairlisRoundResources
import SlispCompiler.Correctness.FullImagePairlisConsPrepResources
import SlispCompiler.Correctness.FullImagePairlisPushResources
import SlispCompiler.Correctness.FullImageFreshTripleRead

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Actual363 restores DX from the new environment result; its odd RAM fetch
leaves the natural fresh364 queue. -/
theorem fullCompile_pairlis_restore_environment_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat} {oldEnvironment newEnvironment : Ptr}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve oldEnvironment)
    (entry : before.bus.machine.arch.ip=363) (result : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr newEnvironment)
    (bound : SectorLisp.X86.PtrInHeap semantic.eval.data.next newEnvironment)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImagePairlisEnvXchgFreshReturned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImagePairlisEnvXchgFreshReturned profiles before).bus.machine.arch ∧
      FullImageCallPre image semantic (fullImagePairlisEnvXchgFreshReturned profiles before).bus.machine.arch limit reserve newEnvironment ∧
      (fullImagePairlisEnvXchgFreshReturned profiles before).bus.machine.arch.ip=364 ∧
      (fullImagePairlisEnvXchgFreshReturned profiles before).bus.machine.arch.regs .ax=before.bus.machine.arch.regs .dx ∧
      (fullImagePairlisEnvXchgFreshReturned profiles before).bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (fullImagePairlisEnvXchgFreshReturned profiles before).bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      (∀ offset : Word, SectorLisp.X86.loadWord (fullImagePairlisEnvXchgFreshReturned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before (fullImagePairlisEnvXchgFreshReturned profiles before) := by
  have window := fullCompile_pairlis_originalWindow compiled pre.runtimeWrites (offset := 363) (length := 1) (by decide) (by decide)
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x92 := by
    rw [fullImageRetCodeAddress,quiet.cursor,entry,pre.codeSegment]
    simpa [show SectorLisp.X86.binaryByte 363=146 by rfl] using window 0 (by decide)
  have aligned : (PrefetchBus.target before.bus.machine).aligned=false := by
    rw [PrefetchBus.target,quiet.cursor,entry,pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide
  let final := fullImagePairlisEnvXchgFreshReturned profiles before
  have run := fullImage_pairlis_env_xchg_fresh_event_step profiles haltProfile waitProfile quiet.queue opcode quiet.owner platform quiet.world quiet.running
    quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision
  have core := fullImage_pairlis_env_xchg_fresh_returned_core profiles before quiet.cursor opcode
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve newEnvironment :=
    pre.argument_frame rfl rfl rfl rfl rfl rfl rfl result bound
  have ip : final.bus.machine.arch.ip=364 := by change before.bus.machine.arch.ip+1=364;rw [entry];rfl
  have queue : final.bus.machine.prefetch.bytes=[] := by change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=[];simp [fullImageRetFreshConsumed,aligned]
  have cursor : final.bus.machine.prefetch.nextOffset=364 := by
    change before.bus.machine.prefetch.nextOffset+(if (PrefetchBus.target before.bus.machine).aligned then 2 else 1)=364
    rw [quiet.cursor,entry,aligned];rfl
  have resumed : FullImageGcRecursiveEventQuiet before final := {
    world := rfl,inputs := rfl,queue := queue,cursor := cursor.trans ip.symm,owner := quiet.owner,running := rfl,noReset := quiet.noReset,
    previousReset := quiet.previousReset,boundary := quiet.boundary,idle := quiet.idle,acknowledge := quiet.acknowledge,unlocked := rfl,
    noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := quiet.noTrap,
    noGrant := fullImage_pairlis_env_xchg_fresh_returned_noGrant profiles before quiet.unlocked quiet.noGrant,
    decision := fullImage_pairlis_env_xchg_fresh_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap }
  exact ⟨_,run,core,common,ip,rfl,rfl,rfl,fun _ => rfl,resumed⟩

/-- Actual364 POP DI reads savedps from SS:SP; aligned fetch retains the real
365EB opcode and cursor366 for the repeat jump. -/
theorem fullCompile_pairlis_restore_tail_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=364) (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImageFreshPopDiReturned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageFreshPopDiReturned profiles before).bus.machine.arch ∧
      FullImageCallPre image semantic (fullImageFreshPopDiReturned profiles before).bus.machine.arch limit reserve localEnvironment ∧
      (fullImageFreshPopDiReturned profiles before).bus.machine.arch.regs .di=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      (fullImageFreshPopDiReturned profiles before).bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      (fullImageFreshPopDiReturned profiles before).bus.machine.arch.regs .ax=before.bus.machine.arch.regs .ax ∧
      (fullImageFreshPopDiReturned profiles before).bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      (∀ offset : Word, SectorLisp.X86.loadWord (fullImageFreshPopDiReturned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before (fullImageFreshPopDiReturned profiles before) 0xeb 365 366 := by
  have window := fullCompile_pairlis_originalWindow compiled pre.runtimeWrites (offset := 364) (length := 2) (by decide) (by decide)
  have opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine)=0x5f := by
    rw [fullImageRetCodeAddress,quiet.cursor,entry,pre.codeSegment]
    simpa [show SectorLisp.X86.binaryByte 364=95 by rfl] using window 0 (by decide)
  have aligned : (PrefetchBus.target before.bus.machine).aligned=true := by
    rw [PrefetchBus.target,quiet.cursor,entry,pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide
  have high : BusAccess.highByte (fullImageRetCodeWord before.bus.machine)=0xeb := by
    rw [fullImageRetCodeWord,fullImageRetCodeAddress,quiet.cursor,entry,pre.codeSegment,fullImageRam_read16_highByte]
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 364+1=SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 365 by rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment];decide]
    simpa [show SectorLisp.X86.binaryByte 365=235 by rfl] using window 1 (by decide)
  let final := fullImageFreshPopDiReturned profiles before
  have run := fullImage_fresh_pop_di_event_step profiles haltProfile waitProfile quiet.queue opcode quiet.owner platform quiet.world quiet.running
    quiet.noReset quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.noGrant
  have core := fullImage_fresh_pop_di_returned_core profiles before quiet.cursor opcode
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment := fullImage_pairlis_pop_resources pre upper
  have queue : final.bus.machine.prefetch.bytes=[0xeb] := by change (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes=_;simp [fullImageRetFreshConsumed,aligned,high]
  have cursor : final.bus.machine.prefetch.nextOffset=366 := by
    change before.bus.machine.prefetch.nextOffset+(if (PrefetchBus.target before.bus.machine).aligned then 2 else 1)=366
    rw [quiet.cursor,entry,aligned];rfl
  have ip : final.bus.machine.arch.ip=365 := by change before.bus.machine.arch.ip+1=365;rw [entry];rfl
  have resumed : FullImagePairlisQueuedQuiet before final 0xeb 365 366 := {
    world := rfl,inputs := rfl,queue := queue,cursor := cursor,entry := ip,owner := quiet.owner,running := rfl,noReset := quiet.noReset,
    previousReset := quiet.previousReset,boundary := quiet.boundary,idle := quiet.idle,acknowledge := quiet.acknowledge,unlocked := rfl,
    noNmi := quiet.noNmi,noIntr := quiet.noIntr,noTrap := quiet.noTrap,
    noGrant := fullImage_fresh_pop_di_returned_noGrant profiles before quiet.unlocked quiet.noGrant,
    decision := fullImage_fresh_pop_di_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap }
  exact ⟨_,run,core,common,rfl,rfl,rfl,rfl,fun _ => rfl,resumed⟩

end SlispCompiler.Correctness
