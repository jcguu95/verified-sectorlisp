import SlispCompiler.Correctness.FullImagePairlisRepeatEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- The actual short repeat preserves the updated environment contract and
all stack words, and flushes its RAM-derived queue to344. -/
theorem fullCompile_pairlis_repeat_continuation_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImagePairlisQueuedQuiet before before 0xeb 365 366) :
    ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary (fullImagePairlisRepeatReturned profiles before)) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImagePairlisRepeatReturned profiles before).bus.machine.arch ∧
      FullImageCallPre image semantic (fullImagePairlisRepeatReturned profiles before).bus.machine.arch limit reserve localEnvironment ∧
      (fullImagePairlisRepeatReturned profiles before).bus.machine.arch.ip=344 ∧
      (fullImagePairlisRepeatReturned profiles before).bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      (fullImagePairlisRepeatReturned profiles before).bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word, SectorLisp.X86.loadWord (fullImagePairlisRepeatReturned profiles before).bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before (fullImagePairlisRepeatReturned profiles before) := by
  let final := fullImagePairlisRepeatReturned profiles before
  obtain ⟨ip,queue,cursor,regs,segments,memory,flags⟩ := fullImage_pairlis_repeat_returned_frame profiles before quiet.entry
  have common : FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment :=
    pre.argument_frame memory segments (congrFun regs .cx) (congrFun regs .bp) (congrFun regs .sp) (congrFun regs .bx)
      (congrArg SectorLisp.X86.Flags.direction flags) ((congrFun regs .dx).trans pre.environmentWord) pre.environmentBound
  have resumed : FullImageGcRecursiveEventQuiet before final := {
    world := rfl, inputs := rfl, queue := queue, cursor := cursor.trans ip.symm,
    running := rfl, unlocked := rfl,
    owner := by simpa only [final,fullImagePairlisRepeatReturned,InputControl.afterInstruction,fullImagePairlisRepeatRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,fullImagePairlisRepeatDecoded,Prefetch.reinitialize,SectorLisp.X86.setIp,fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImageFreshByteConsumed,fullImagePairlisRepeatInitial,Prefetch.consume,ite_true] using quiet.owner,
    noReset := by simpa only [final,fullImagePairlisRepeatReturned,InputControl.afterInstruction,fullImagePairlisRepeatRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,fullImagePairlisRepeatDecoded,Prefetch.reinitialize,SectorLisp.X86.setIp,fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImageFreshByteConsumed,fullImagePairlisRepeatInitial,Prefetch.consume,ite_true] using quiet.noReset,
    previousReset := by simpa only [final,fullImagePairlisRepeatReturned,InputControl.afterInstruction,fullImagePairlisRepeatRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,fullImagePairlisRepeatDecoded,Prefetch.reinitialize,SectorLisp.X86.setIp,fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImageFreshByteConsumed,fullImagePairlisRepeatInitial,Prefetch.consume,ite_true] using quiet.previousReset,
    boundary := by simpa only [final,fullImagePairlisRepeatReturned,InputControl.afterInstruction,fullImagePairlisRepeatRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,fullImagePairlisRepeatDecoded,Prefetch.reinitialize,SectorLisp.X86.setIp,fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImageFreshByteConsumed,fullImagePairlisRepeatInitial,Prefetch.consume,ite_true] using quiet.boundary,
    idle := by simpa only [final,fullImagePairlisRepeatReturned,InputControl.afterInstruction,fullImagePairlisRepeatRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,fullImagePairlisRepeatDecoded,Prefetch.reinitialize,SectorLisp.X86.setIp,fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImageFreshByteConsumed,fullImagePairlisRepeatInitial,Prefetch.consume,ite_true] using quiet.idle,
    acknowledge := by simpa only [final,fullImagePairlisRepeatReturned,InputControl.afterInstruction,fullImagePairlisRepeatRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,fullImagePairlisRepeatDecoded,Prefetch.reinitialize,SectorLisp.X86.setIp,fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImageFreshByteConsumed,fullImagePairlisRepeatInitial,Prefetch.consume,ite_true] using quiet.acknowledge,
    noNmi := by simpa only [final,fullImagePairlisRepeatReturned,InputControl.afterInstruction,fullImagePairlisRepeatRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,fullImagePairlisRepeatDecoded,Prefetch.reinitialize,SectorLisp.X86.setIp,fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImageFreshByteConsumed,fullImagePairlisRepeatInitial,Prefetch.consume,ite_true] using quiet.noNmi,
    noIntr := by simpa only [final,fullImagePairlisRepeatReturned,InputControl.afterInstruction,fullImagePairlisRepeatRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,fullImagePairlisRepeatDecoded,Prefetch.reinitialize,SectorLisp.X86.setIp,fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImageFreshByteConsumed,fullImagePairlisRepeatInitial,Prefetch.consume,ite_true] using quiet.noIntr,
    noTrap := by simpa only [final,fullImagePairlisRepeatReturned,InputControl.afterInstruction,fullImagePairlisRepeatRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,fullImagePairlisRepeatDecoded,Prefetch.reinitialize,SectorLisp.X86.setIp,fullImagePairlisRepeatData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisRepeatConsumed,fullImageFreshByteConsumed,fullImagePairlisRepeatInitial,Prefetch.consume,ite_true] using quiet.noTrap,
    noGrant := fullImage_pairlis_repeat_returned_noGrant profiles before quiet.unlocked quiet.noGrant,
    decision := fullImage_pairlis_repeat_returned_decision profiles before quiet.noNmi quiet.noIntr quiet.noTrap }
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord
    rw [memory,segments]
  exact ⟨_,fullCompile_pairlis_repeat_event_step profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment platform quiet,
    fullCompile_pairlis_repeat_returned_core profiles before compiled pre.runtimeWrites pre.codeSegment quiet.entry,common,ip,regs,memory,words,resumed⟩

/-- One shared three-event witness restores the second Cons result at363,
reads the real saved parameter tail at364, and repeats at344. -/
theorem fullCompile_pairlis_round_tail3_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat} {oldEnvironment newEnvironment : Ptr}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve oldEnvironment)
    (entry : before.bus.machine.arch.ip=363) (result : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr newEnvironment)
    (bound : SectorLisp.X86.PtrInHeap semantic.eval.data.next newEnvironment)
    (upper : (before.bus.machine.arch.regs .sp).toNat+3<32768)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve newEnvironment ∧
      final.bus.machine.arch.ip=344 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr oldEnvironment ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) ∧
      final.bus.machine.arch.regs .si=before.bus.machine.arch.regs .si ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨firstEvent,firstRun,firstCore,firstCommon,firstIp,firstAx,firstSp,firstSi,firstWords,firstQuiet⟩ :=
    fullCompile_pairlis_restore_environment_events profiles haltProfile waitProfile compiled pre entry result bound platform quiet
  let first := fullImagePairlisEnvXchgFreshReturned profiles before
  obtain ⟨secondEvent,secondRun,secondCore,secondCommon,secondDi,secondSp,secondAx,secondSi,secondWords,secondQuiet⟩ :=
    fullCompile_pairlis_restore_tail_events profiles haltProfile waitProfile compiled firstCommon firstIp
      (by rw [firstSp];exact upper) platform {firstQuiet with inputs := rfl}
  let second := fullImageFreshPopDiReturned profiles first
  obtain ⟨thirdEvent,thirdRun,thirdCore,thirdCommon,thirdIp,thirdRegs,thirdMemory,thirdWords,thirdQuiet⟩ :=
    fullCompile_pairlis_repeat_continuation_events profiles haltProfile waitProfile compiled secondCommon platform {secondQuiet with inputs := rfl}
  let final := fullImagePairlisRepeatReturned profiles second
  have runs : RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before)
      [firstEvent,secondEvent,thirdEvent] (.ordinary final) :=
    RunControl.Steps.next firstRun (RunControl.Steps.next secondRun (RunControl.Steps.next thirdRun (RunControl.Steps.refl _)))
  have cores : SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch :=
    SectorLisp.X86.ArchitectureCore.Steps.succ firstCore (SectorLisp.X86.ArchitectureCore.Steps.succ secondCore
      (SectorLisp.X86.ArchitectureCore.Steps.succ thirdCore (SectorLisp.X86.ArchitectureCore.Steps.zero _)))
  have di : final.bus.machine.arch.regs .di=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [congrFun thirdRegs .di,secondDi,firstSp,firstWords]
  exact ⟨final,_,runs,cores,thirdCommon,thirdIp,((congrFun thirdRegs .ax).trans secondAx).trans (firstAx.trans pre.environmentWord),di,
    ((congrFun thirdRegs .si).trans secondSi).trans firstSi,((congrFun thirdRegs .sp).trans secondSp).trans (congrArg (fun sp : Word => sp+2) firstSp),
    thirdMemory,fun offset => (thirdWords offset).trans ((secondWords offset).trans (firstWords offset)),
    {thirdQuiet with inputs := thirdQuiet.inputs.trans (secondQuiet.inputs.trans firstQuiet.inputs)}⟩

end SlispCompiler.Correctness
