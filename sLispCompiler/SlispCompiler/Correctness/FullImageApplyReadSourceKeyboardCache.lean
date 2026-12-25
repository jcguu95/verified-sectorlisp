import SlispCompiler.Correctness.FullImageApplyReadSourceKeyboardReturnReady
import SlispCompiler.Correctness.FullImageRead21SourceKeyboardCache
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Original READ334 through actual native INT/handler/IRET/MOV BP,AX.
The new input BP and original Lisp cache view are explicit.
Aided by Muse Spark and Codex. -/
theorem fullCompile_apply_read_source_keyboard_cache
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve sourceReserve : Nat}
    {localEnvironment arguments result : Ptr} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy} {environment : InterruptLifecycle.Environment Memory}
    {keyboardCursor : Word} {key : SectorLisp.X86.BiosKey} {remaining : List SectorLisp.X86.BiosKey}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (source : SectorLisp.X86.RuntimeApplyResourceBudget policy limit semantic (.atom symbol) arguments
      localEnvironment output result observations sourceReserve)
    (kind : AssemblyLisp.builtinKind symbol=.read)
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom symbol))
    (argumentWord : before.bus.machine.arch.regs .si=SectorLisp.X86.encodePtr arguments)
    (entry : before.bus.machine.arch.ip=334)
    (nativeReserve : 15906≤reserve)
    (nonspace : 32<(AssemblyConcrete.readerInput semantic).pending.toNat)
    (capacity : 32768+4*semantic.eval.data.next≤65528)
    (available : world.keys=key::remaining)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ first rest target middle returned final prefixEvents serviceEvents moveEvent,
      lookupLabel image.labels 9=.ok target ∧ lookupLabel image.labels 20=.ok (target+14) ∧ lookupLabel image.labels 21=.ok (target+40) ∧
      symbol=23 ∧ AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) prefixEvents (.ordinary middle) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary middle) serviceEvents (.ordinary returned) ∧
      serviceEvents.length=21 ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary returned) moveEvent (.ordinary final) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary middle) (serviceEvents++[moveEvent]) (.ordinary final) ∧
      (serviceEvents++[moveEvent]).length=22 ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) (prefixEvents++serviceEvents++[moveEvent]) (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 40 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 40 before.bus.machine.arch final.bus.machine.arch world {world with keys:=remaining} [.keyboard key] ∧
      final.bus.machine.arch=fullImageGetTokenKeyboardCached returned.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+46) ∧
      final.bus.machine.arch.regs .ax=key.word ∧ final.bus.machine.arch.regs .bp=key.word ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodeCell semantic.eval.data.next+1 ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch (32768+4*semantic.eval.data.next) [(AssemblyConcrete.readerInput semantic).pending] ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=BitVec.ofNat 16 65528 ∧
      FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp (before.bus.machine.arch.regs .bp)) limit (reserve-2) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=(if (target+44)%2=0 then [] else [0xe8]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+46+(if (target+44)%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch {world with keys:=remaining} (keyboardCursor+2) := by
  obtain ⟨first,rest,target,middle,returned,prefixEvents,serviceEvents,found,scanFound,nextFound,symbolEq,cell,
    prefixRun,serviceRun,serviceLength,wholeRun,core39,bios39,_,returnedIp,returnedAX,returnedDI,returnedToken,firstBound,
    returnedDL,returnedBoundary,returnedPre,returnedStack,returnedSaved,words,_,_,returnedInputs,_,_,returnedKeyboard,returnedQuiet⟩ :=
    fullCompile_apply_read_source_keyboard_return_ready auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data
      source kind functionWord argumentWord entry nativeReserve nonspace capacity available platform quiet
  obtain ⟨final,moveEvent,moveRun,moveCpu,moveCore,moveBios,actual,finalIp,bp,regs,memory,segments,_,resources,token2,
    words2,queue2,cursor2,ready2,keyboard2⟩ :=
    fullCompile_read21_source_keyboard_cache {world with keys:=remaining} profiles haltProfile waitProfile compiled returnedPre returnedKeyboard
      nextFound (by simpa [Nat.add_assoc] using returnedIp) returnedToken platform {returnedQuiet with inputs:=rfl}
  have oldBP : returned.bus.machine.arch.regs .bp=before.bus.machine.arch.regs .bp :=
    returnedPre.representation.runtime.evaluation.cache.trans pre.representation.runtime.evaluation.cache.symm
  have sourceResources : FullImageExecutionPre image semantic (SectorLisp.X86.setReg final.bus.machine.arch .bp (before.bus.machine.arch.regs .bp)) limit (reserve-2) := by
    rw [←oldBP];exact resources
  have stack : final.bus.machine.arch.regs .sp=returned.bus.machine.arch.regs .sp := regs .sp (by decide)
  have saved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 := by
    rw [stack];exact (words2 _).trans returnedSaved
  have callerWords (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (words2 offset).trans (words offset above bounded)
  have pending : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,Bool.false_eq_true,↓reduceIte,Nat.div_one] at returnedDL ⊢
    rw [regs .dx (by decide)];exact returnedDL
  have boundary : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=BitVec.ofNat 16 65528 := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments];exact returnedBoundary
  have tail : RunControl.Steps environment profiles haltProfile waitProfile (.ordinary returned) [moveEvent] (.ordinary final) := .next moveRun (.refl _)
  exact ⟨first,rest,target,middle,returned,final,prefixEvents,serviceEvents,moveEvent,found,scanFound,nextFound,symbolEq,cell,
    prefixRun,serviceRun,serviceLength,moveRun,RunControl.steps_trans serviceRun tail,
    by simp only [List.length_append,serviceLength,List.length_singleton],RunControl.steps_trans wholeRun tail,
    fullImageGcArchitectureCore_steps_trans core39 (.succ moveCore (.zero _)),
    by simpa using SectorLisp.X86.bios_execution_append bios39 moveBios,actual,
    by simpa [Nat.add_assoc] using finalIp,(regs .ax (by decide)).trans returnedAX,bp.trans returnedAX,
    (regs .di (by decide)).trans returnedDI,token2,firstBound,pending,boundary,sourceResources,stack.trans returnedStack,saved,callerWords,
    by simpa [Nat.add_assoc] using queue2,by simpa [Nat.add_assoc] using cursor2,
    {ready2 with inputs:=ready2.inputs.trans returnedInputs},keyboard2.stub,keyboard2⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_keyboard_cache
