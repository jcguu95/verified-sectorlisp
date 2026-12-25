import SlispCompiler.Correctness.FullImageEvconRestoreLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconTestLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconReturnBranchLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvconSkipLiveBiosEvents
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
/- Actual POP397, TEST398, branch400 and CDR388 retain complete RAM and
loaded firmware at the same event endpoints. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
theorem fullCompile_evcon_restore_firmware_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=397)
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
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch := by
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
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := rfl
  refine ⟨final,_,run,core,bios,ip,rfl,rfl,?_,common,fun _ => rfl,resumed,memory,stub.memory_frame memory⟩
  intro reg notDi notSp
  change (fullImageFreshPopDiArch before.bus.machine.arch).regs reg=_
  simp [fullImageFreshPopDiArch,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,notDi,notSp]


theorem fullCompile_evcon_test_firmware_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=398)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=400 ∧
      (final.bus.machine.arch.flags.zero=true ↔ before.bus.machine.arch.regs .ax=0) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch := by
  have window := fullCompile_evconReturn_originalWindow compiled pre.runtimeWrites
  have bytes : FullImageNativeTestAxBytes before.bus.machine 398 := by
    constructor <;> rw [pre.codeSegment]
    · exact window 1 (by decide)
    · exact window 2 (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,arch,common,prefetch,words,ready⟩ :=
    fullImage_native_test_ax_live_execution (auxiliary:=auxiliary) false profiles haltProfile waitProfile pre bytes fixed (by decide) entry
      quiet.queue (quiet.cursor.trans entry) (by intro h;cases h) platform quiet.toNativeReady
  have cpu := fullImage_native_test_ax_returned_cpu false profiles 398 auxiliary before bytes entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have ip : final.bus.machine.arch.ip=400 := by rw [arch];change before.bus.machine.arch.ip+2=400;rw [entry];rfl
  have zero : final.bus.machine.arch.flags.zero=true ↔ before.bus.machine.arch.regs .ax=0 := by
    rw [arch];change (SectorLisp.X86.evalAtomTest auxiliary before.bus.machine.arch).flags.zero=true ↔ _
    exact (SectorLisp.X86.eval_atom_test_flags auxiliary before.bus.machine.arch).1
  have regs : final.bus.machine.arch.regs=before.bus.machine.arch.regs := by rw [arch];rfl
  have queue : final.bus.machine.prefetch.bytes=[] := by rw [prefetch];rfl
  have cursor : final.bus.machine.prefetch.nextOffset=400 := by rw [prefetch];rfl
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [arch];rfl
  exact ⟨final,event,run,core,bios,ip,zero,regs,common,words,ready.fresh queue (cursor.trans ip.symm),memory,stub.memory_frame memory⟩


theorem fullCompile_evcon_return_branch_firmware_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=400)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then 388 else 402) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch := by
  have window := fullCompile_evconReturn_originalWindow compiled pre.runtimeWrites
  have bytes : FullImageRel14BranchBytes .equal before.bus.machine 400 := by
    constructor <;> rw [pre.codeSegment]
    · exact window 3 (by decide)
    · exact window 4 (by decide)
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,event,run,core,bios,arch,common,prefetch,words,ready⟩ :=
    fullImage_rel14_branch_live_bios_execution .equal false biosWorld profiles haltProfile waitProfile pre bytes fixed (by decide) entry
      quiet.queue (quiet.cursor.trans entry) (by intro h;cases h) platform quiet.toNativeReady
  have ip : final.bus.machine.arch.ip=(if before.bus.machine.arch.flags.zero then 388 else 402) := by
    rw [arch]
    change (SectorLisp.X86.execute (.branch .equal (SectorLisp.X86.signedByte 242)) 2 before.bus.machine.arch).ip=_
    cases zero : before.bus.machine.arch.flags.zero <;>
      simp [SectorLisp.X86.execute,SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,zero,entry,SectorLisp.X86.signedByte]
  have regs : final.bus.machine.arch.regs=before.bus.machine.arch.regs := by
    rw [arch]
    cases zero : before.bus.machine.arch.flags.zero <;> simp [FullImageRel14BranchKind.coreInstruction,FullImageRel14BranchKind.coreCondition,
      SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,
      SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,zero]
  have queue : final.bus.machine.prefetch.bytes=[] := by
    rw [prefetch]
    cases zero : before.bus.machine.arch.flags.zero <;>
      simp [FullImageRel14BranchKind.taken,FullImageRel14BranchKind.condition,ControlFlow.conditionHolds,zero,
        fullImageRel14BranchConsumed,fullImageFreshTwoConsumed]
  have cursor : final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip := by
    rw [prefetch,arch,←fullImage_rel14_branch_arch]
    cases zero : before.bus.machine.arch.flags.zero <;>
      simp [FullImageRel14BranchKind.taken,FullImageRel14BranchKind.condition,ControlFlow.conditionHolds,zero,
        fullImageRel14BranchConsumed,fullImageFreshTwoConsumed,fullImageRel14BranchArch,ControlFlow.conditionalData,
        ControlFlow.branchTaken,ControlFlow.nextIP,SectorLisp.X86.setIp,entry]
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by
    rw [arch]
    cases zero : before.bus.machine.arch.flags.zero <;> simp [FullImageRel14BranchKind.coreInstruction,FullImageRel14BranchKind.coreCondition,
      SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,
      SectorLisp.X86.conditionHolds,SectorLisp.X86.setIp,zero]
  exact ⟨final,event,run,core,bios,ip,regs,common,words,ready.fresh queue cursor,memory,stub.memory_frame memory⟩


theorem fullCompile_evcon_skip_firmware_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment clauses ignored tail : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=388)
    (cell : AssemblyLisp.fetch semantic.eval clauses=some (ignored,tail))
    (clausesWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=390 ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr tail ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next tail ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.di → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch := by
  let final := fullImageEvconSkipReturned profiles before
  obtain ⟨run,core⟩ := fullCompile_evcon_skip_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform entry quiet
  have arch : final.bus.machine.arch=fullImageEvconSkipArch before.bus.machine.arch := fullImage_evcon_skip_returned_arch profiles before
  have cpu := fullCompile_evcon_skip_cpu compiled pre.runtimeWrites pre.codeSegment entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have fields := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell
  have value : final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr tail := by
    rw [arch,fullImage_evcon_skip_value,pre.bx,clausesWord]
    simpa [BitVec.add_comm] using fields.2.2
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment := by
    rw [arch];exact pre.argument_frame rfl rfl rfl rfl rfl rfl rfl pre.environmentWord pre.environmentBound
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by rw [arch];rfl
  have ip : final.bus.machine.arch.ip=390 := by rw [arch];change before.bus.machine.arch.ip+2=390;rw [entry];rfl
  have resumed : FullImageGcRecursiveEventQuiet before final :=
    ⟨rfl,rfl,rfl,(show final.bus.machine.prefetch.nextOffset=390 from rfl).trans ip.symm,quiet.owner,rfl,quiet.noReset,quiet.previousReset,
      quiet.boundary,quiet.idle,quiet.acknowledge,rfl,quiet.noNmi,quiet.noIntr,quiet.noTrap,
      fullImage_evcon_skip_noGrant profiles before quiet.unlocked quiet.noGrant,fullImage_evcon_skip_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  have memory : final.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [arch];rfl
  refine ⟨final,_,run,core,bios,ip,value,fields.1.2,?_,common,words,resumed,memory,stub.memory_frame memory⟩
  intro reg notDi;rw [arch]
  simp [fullImageEvconSkipArch,fullImageEvCadrMovArch,fullImageEvCadrMovReg,ExecutionData.advance,SectorLisp.X86.setReg,SectorLisp.X86.setIp,notDi]


end SlispCompiler.Correctness
