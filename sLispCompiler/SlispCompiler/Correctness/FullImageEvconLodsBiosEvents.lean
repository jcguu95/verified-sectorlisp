import SlispCompiler.Correctness.FullImageEvconLodsEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

theorem fullImage_evcon_lods_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageEvconLodsReturned profiles before).bus
      (fullImageEvconLodsReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageEvconLodsReturned,InputControl.afterInstruction,
    fullImageEvconLodsRetired,ExecutionPhases.retire,fullImageEvconLodsData,ExecutionPhases.begin,
    ExecutionData.beginInstruction,fullImageEvconLodsConsumed,Prefetch.consume,fullImagePairlisLodsDecoded,
    Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_evcon_lods_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageEvconLodsReturned profiles before).bus.machine.arch.flags
      (fullImageEvconLodsReturned profiles before).bus.machine.pending
      (fullImageEvconLodsReturned profiles before).bus.machine.recognition
      (fullImageEvconLodsReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageEvconLodsReturned,InputControl.afterInstruction,fullImageEvconLodsRetired,ExecutionPhases.retire,
      fullImageEvconLodsData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageEvconLodsConsumed,Prefetch.consume,
      fullImagePairlisLodsDecoded,fullImagePairlisLodsArch,ExecutionData.advance,
      StringData.finishIteration,StringData.updateIndices,writeAccumulator,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,
      Retirement.trapAt,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

/-- No source, heap, namespace, spare, code or higher caller bytes are written. -/
theorem fullCompile_evcon_lods_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment clause test body : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (cell : AssemblyLisp.fetch semantic.eval clause=some (test,body))
    (clauseWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr clause)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImagePairlisQueuedQuiet before before 0xad 393 394) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch.ip=394 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr test ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next test ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si+2 ∧
      (∀ reg,reg≠SectorLisp.X86.Reg.ax → reg≠SectorLisp.X86.Reg.si → final.bus.machine.arch.regs reg=before.bus.machine.arch.regs reg) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  let final := fullImageEvconLodsReturned profiles before
  obtain ⟨run,core,arch⟩ := fullCompile_evcon_lods_events profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment quiet.entry platform quiet
  have cpu := fullCompile_evcon_lods_cpu compiled pre.runtimeWrites pre.codeSegment quiet.entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  have fields := SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation cell
  have word : SectorLisp.X86.loadWord before.bus.machine.arch .ds (before.bus.machine.arch.regs .si)=SectorLisp.X86.encodePtr test := by rw [clauseWord];exact fields.2.1
  have value : final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr test := by
    rw [arch];change SectorLisp.X86.loadWord before.bus.machine.arch .ds (before.bus.machine.arch.regs .si)=_;exact word
  have si : final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si+2 := by rw [arch];simp [SectorLisp.X86.pairlisArgument,SectorLisp.X86.pairlisSiteInstruction,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.lodswData,SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.stringDelta,pre.direction]
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment := by rw [arch];exact fullImage_pairlis_lods_resources pre
  have loaded : DataBytesLoaded image final.bus.machine.arch := by rw [arch];exact data
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by rw [arch];rfl
  have cursor : final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip := by
    change before.bus.machine.prefetch.nextOffset=(SectorLisp.X86.pairlisArgument before.bus.machine.arch).ip
    change before.bus.machine.prefetch.nextOffset=before.bus.machine.arch.ip+1
    rw [quiet.cursor,quiet.entry];rfl
  have finalQuiet : FullImageGcRecursiveEventQuiet before final :=
    ⟨rfl,rfl,rfl,cursor,quiet.owner,rfl,quiet.noReset,quiet.previousReset,quiet.boundary,quiet.idle,quiet.acknowledge,rfl,quiet.noNmi,quiet.noIntr,quiet.noTrap,
      fullImage_evcon_lods_noGrant profiles before quiet.unlocked quiet.noGrant,fullImage_evcon_lods_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap⟩
  have ip : final.bus.machine.arch.ip=394 := by rw [arch];change before.bus.machine.arch.ip+1=394;rw [quiet.entry];rfl
  refine ⟨final,_,run,core,bios,ip,value,fields.1.1,si,?_,common,loaded,words,finalQuiet⟩
  intro reg notAx notSi;rw [arch];simp [SectorLisp.X86.pairlisArgument,SectorLisp.X86.pairlisSiteInstruction,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,SectorLisp.X86.lodswData,SectorLisp.X86.setReg,SectorLisp.X86.setIp,notAx,notSi]

end SlispCompiler.Correctness
