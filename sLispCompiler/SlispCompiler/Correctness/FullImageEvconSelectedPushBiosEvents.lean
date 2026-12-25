import SlispCompiler.Correctness.FullImageEvconSelectedPushResources
import SlispCompiler.Correctness.FullImageEvCadr3SourceEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_evcon_selected_push_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State SectorLisp.X86.Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageEvconSelectedPushReturned profiles before).bus
      (fullImageEvconSelectedPushReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageEvconSelectedPushReturned,InputControl.afterInstruction,fullImageEvconSelectedPushRetired,
    ExecutionPhases.retire,fullImageEvconSelectedPushWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,
    fullImageEvconSelectedPushData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,
    fullImageEvconSelectedPushDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_evcon_selected_push_decision (profiles : ExecutionData.Profiles) (before : InputControl.State SectorLisp.X86.Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageEvconSelectedPushReturned profiles before).bus.machine.arch.flags
      (fullImageEvconSelectedPushReturned profiles before).bus.machine.pending
      (fullImageEvconSelectedPushReturned profiles before).bus.machine.recognition
      (fullImageEvconSelectedPushReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageEvconSelectedPushReturned,InputControl.afterInstruction,fullImageEvconSelectedPushRetired,ExecutionPhases.retire,
      fullImageEvconSelectedPushWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,
      fullImageEvconSelectedPushData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,
      fullImageEvconSelectedPushDecoded,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,
      Retirement.windowFor,Retirement.trapAt,fullImageEvconSelectedPushArch,fullImageEvconSelectedPushInstruction,SectorLisp.X86.RuntimeCore.execute,
      SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.execute,SectorLisp.X86.readOperand,
      SectorLisp.X86.writeOperand,SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,
      SectorLisp.X86.setMemory,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

/-- Actual FF35 reads the current clause from DS:DI before two stack writes. -/
theorem fullCompile_evcon_selected_push_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve childReserve : Nat} {localEnvironment clauses clause rest : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=402)
    (covered : 2+childReserve≤reserve) (dataLower : 4098≤(before.bus.machine.arch.regs .sp).toNat)
    (cell : AssemblyLisp.fetch semantic.eval clauses=some (clause,rest))
    (clausesWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=404 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.sp → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr clause ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let final := fullImageEvconSelectedPushReturned profiles before
  obtain ⟨run,core⟩ := fullCompile_evcon_selected_push_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform entry quiet
  have arch : final.bus.machine.arch=fullImageEvconSelectedPushArch before.bus.machine.arch := fullImage_evcon_selected_push_returned_arch profiles before
  have cpu := fullCompile_evcon_selected_push_cpu compiled pre.runtimeWrites pre.codeSegment entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have fields := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell
  have value : fullImageEvconSelectedPushValue before.bus.machine.arch=SectorLisp.X86.encodePtr clause := by
    change SectorLisp.X86.loadWord before.bus.machine.arch .ds (before.bus.machine.arch.regs .di+0)=_
    have zero : before.bus.machine.arch.regs .di+0=before.bus.machine.arch.regs .di := by simp
    rw [zero,clausesWord];exact fields.2.1
  have saved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=SectorLisp.X86.encodePtr clause := by
    rw [arch,fullImage_evcon_selected_push_saved,value]
  have common : FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment := by
    rw [arch];exact fullImage_evcon_selected_push_resources compiled pre covered
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by omega
  have offset : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := SectorLisp.X86.word_decrement_toNat _ 2 lower
  have layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2) :=
    ⟨pre.representation.runtime.evaluation.heap.ds,ss,by rw [offset];have := pre.room.lower;omega,by rw [offset];have := pre.room.upper;omega⟩
  have loaded : DataBytesLoaded image final.bus.machine.arch := by
    have stored := data.fullImage_stack_store compiled layout (value:=fullImageEvconSelectedPushValue before.bus.machine.arch) (by rw [offset];omega)
    intro i byte member;rw [arch,fullImage_evcon_selected_push_memory];exact stored i byte member
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    rw [arch];exact fullImage_evcon_selected_push_caller_word ss lower pre.room.upper above bounded
  have ip : final.bus.machine.arch.ip=404 := by rw [arch];change before.bus.machine.arch.ip+2=404;rw [entry];rfl
  have world : final.world=final.bus.machine.arch.memory := by rw [arch,fullImage_evcon_selected_push_memory];rfl
  have resumed : FullImageGcRecursiveEventQuiet before final :=
    ⟨world,rfl,rfl,(show final.bus.machine.prefetch.nextOffset=404 from rfl).trans ip.symm,quiet.owner,rfl,quiet.noReset,quiet.previousReset,
      quiet.boundary,quiet.idle,quiet.acknowledge,rfl,quiet.noNmi,quiet.noIntr,quiet.noTrap,
      fullImage_evcon_selected_push_noGrant profiles before quiet.unlocked quiet.noGrant,
      fullImage_evcon_selected_push_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  refine ⟨final,_,run,core,bios,ip,?_,?_,saved,common,loaded,callers,resumed⟩
  · rw [arch];rfl
  · intro reg distinct;rw [arch]
    simp [fullImageEvconSelectedPushArch,fullImageEvconSelectedPushInstruction,SectorLisp.X86.FullCore.execute,
      SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,distinct]

end SlispCompiler.Correctness
