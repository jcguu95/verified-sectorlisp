import SlispCompiler.Correctness.FullImageApplyReadSourceKeyboardXor
import SlispCompiler.Correctness.FullImageRead21SourceKeyboardReturnReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Original READ334 reaches the native post-keyboard instruction through its
real INT16 and complete private handler, retaining the original source contract
and same post-IRET quiet needed by actual MOV/CALL continuation.
Aided by Muse Spark and Codex. -/
theorem fullCompile_apply_read_source_keyboard_return_ready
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
    ∃ first rest target middle final prefixEvents serviceEvents,
      lookupLabel image.labels 9=.ok target ∧ lookupLabel image.labels 20=.ok (target+14) ∧ lookupLabel image.labels 21=.ok (target+40) ∧
      symbol=23 ∧ AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) prefixEvents (.ordinary middle) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary middle) serviceEvents (.ordinary final) ∧
      serviceEvents.length=21 ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) (prefixEvents++serviceEvents) (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 39 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 39 before.bus.machine.arch final.bus.machine.arch world {world with keys:=remaining} [.keyboard key] ∧
      final.bus.machine.arch=fullImageKeyboardQueueReturned middle.bus.machine.arch (SectorLisp.X86.encodeFlags middle.bus.machine.arch.flags) ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+44) ∧
      final.bus.machine.arch.regs .ax=key.word ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodeCell semantic.eval.data.next+1 ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch (32768+4*semantic.eval.data.next) [(AssemblyConcrete.readerInput semantic).pending] ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=BitVec.ofNat 16 65528 ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve-2) ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      final.bus.machine.prefetch.bytes=[] ∧ final.bus.machine.prefetch.nextOffset=final.bus.machine.arch.ip ∧
      final.inputs=before.inputs ∧ final.bus.machine.arch.flags=middle.bus.machine.arch.flags ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch {world with keys:=remaining} (keyboardCursor+2) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨first,rest,target,middle,prefixEvents,found,scanFound,nextFound,symbolEq,cell,prefixRun,_,prefixCore,prefixBios,
    middleIp,middleAX,middleDI,middleToken,firstBound,middleDL,middleBoundary,middlePre,middleStack,middleSaved,words,
    middleQueue,middleCursor,middleReady,middleStub,middleKeyboard⟩ :=
    fullCompile_apply_read_source_keyboard_xor auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data
      source kind functionWord argumentWord entry nativeReserve nonspace capacity platform quiet
  let queued := decide ((target+42)%2=1)
  have parity : (target+14)%2=(target+42)%2 := by simp [Nat.add_mod]
  have modBound := Nat.mod_lt (target+42) (by decide : 0<2)
  have queue : middle.bus.machine.prefetch.bytes=if queued then [0xcd] else [] := by
    rw [middleQueue,parity]
    by_cases even : (target+42)%2=0
    · simp [queued,even]
    · have odd : (target+42)%2=1 := by omega
      simp [queued,odd]
  have cursor : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 ((target+40)+2+(if queued then 1 else 0)) := by
    rw [middleCursor,parity]
    by_cases even : (target+42)%2=0
    · simp [queued,even,Nat.add_assoc]
    · have odd : (target+42)%2=1 := by omega
      simp [queued,odd,Nat.add_assoc]
  have function : SectorLisp.X86.readByteReg middle.bus.machine.arch .ah=0 := by
    simp [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,middleAX]
  obtain ⟨final,serviceEvents,serviceRun,serviceLength,serviceCore,actual,serviceBios,finalPre,finalIp,segments,regs,ax,
    flags,queue2,cursor2,token2,words2,inputs2,keyboard2,quiet2⟩ :=
    fullCompile_read21_source_keyboard_return_ready queued world profiles haltProfile waitProfile compiled middlePre middleKeyboard middleStub
      nextFound (by simpa [Nat.add_assoc] using middleIp) available function middleToken (by omega) (by omega)
      queue cursor (by simp [queued,Nat.add_assoc]) platform {middleReady with inputs:=rfl}
  have stack : final.bus.machine.arch.regs .sp=middle.bus.machine.arch.regs .sp := regs .sp (by decide)
  have saved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 := by
    rw [stack];exact (words2 _ (by omega)).trans middleSaved
  have spNat : (middle.bus.machine.arch.regs .sp).toNat=(before.bus.machine.arch.regs .sp).toNat-2 := by
    rw [middleStack];exact SectorLisp.X86.word_decrement_toNat _ 2 (by have lower:=pre.room.lower;omega)
  have callerWords (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat)
      (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (words2 offset (by rw [spNat];omega)).trans (words offset above bounded)
  have pending : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,Bool.false_eq_true,↓reduceIte,Nat.div_one] at middleDL ⊢
    rw [regs .dx (by decide)];exact middleDL
  have ssds : middle.bus.machine.arch.segments .ss=middle.bus.machine.arch.segments .ds := by
    rw [middlePre.stackSegment,middlePre.dataSegment]
  have ssdsFinal : final.bus.machine.arch.segments .ss=final.bus.machine.arch.segments .ds := by rw [segments];exact ssds
  have boundaryWords := words2 (0xfffe : Word) (by change (middle.bus.machine.arch.regs .sp).toNat≤65534;have upper:=middlePre.room.upper;omega)
  have boundary : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=BitVec.ofNat 16 65528 := by
    unfold SectorLisp.X86.loadWord at boundaryWords
    rw [ssdsFinal,ssds] at boundaryWords
    exact boundaryWords.trans middleBoundary
  exact ⟨first,rest,target,middle,final,prefixEvents,serviceEvents,found,scanFound,nextFound,symbolEq,cell,
    prefixRun,serviceRun,serviceLength,RunControl.steps_trans prefixRun serviceRun,
    fullImageGcArchitectureCore_steps_trans prefixCore serviceCore,
    by simpa using SectorLisp.X86.bios_execution_append prefixBios serviceBios,actual,
    by rw [finalIp,middleIp];exact BitVec.ofNat_add_ofNat (target+42) 2,
    ax,(regs .di (by decide)).trans middleDI,token2,firstBound,pending,boundary,finalPre,stack.trans middleStack,saved,callerWords,
    queue2,cursor2,inputs2.trans middleReady.inputs,flags,keyboard2.stub,keyboard2,
    {quiet2 with inputs:=quiet2.inputs.trans middleReady.inputs}⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_keyboard_return_ready
