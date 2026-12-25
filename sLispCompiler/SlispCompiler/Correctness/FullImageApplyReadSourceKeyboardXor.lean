import SlispCompiler.Correctness.FullImageApplyReadSourceKeyboardNaturalEntry
import SlispCompiler.Correctness.FullImageRead21SourceKeyboardXor
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Original READ334 executes27 actual instructions to native INT16 with AX zero.
Aided by Muse Spark and Codex. -/
theorem fullCompile_apply_read_source_keyboard_xor
    (auxiliary : Bool) (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic output : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {symbol limit reserve sourceReserve : Nat}
    {localEnvironment arguments result : Ptr} {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy} {environment : InterruptLifecycle.Environment Memory}
    {keyboardCursor : SectorLisp.X86.Word}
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
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ first rest target final events,
      lookupLabel image.labels 9=.ok target ∧ lookupLabel image.labels 20=.ok (target+14) ∧ lookupLabel image.labels 21=.ok (target+40) ∧
      symbol=23 ∧ AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 27 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 27 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 27 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+42) ∧
      final.bus.machine.arch.regs .ax=0 ∧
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
      final.bus.machine.prefetch.bytes=(if (target+14)%2=0 then [] else [0xcd]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+42+(if (target+14)%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨first,rest,target,middle,prefixEvents,found,scanFound,nextFound,symbolEq,cell,prefixRun,prefixCpu,prefixCore,prefixBios,
    middleIp,middleDI,middleToken,firstBound,middleDL,middleBoundary,common,middleStack,middleSaved,words,
    middleQueue,middleCursor,middleReady,middleStub,middleKeyboard⟩ :=
    fullCompile_apply_read_source_keyboard_natural_entry auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data
      source kind functionWord argumentWord entry nativeReserve nonspace capacity platform quiet
  let queued := decide ((target+40)%2=1)
  have parity : (target+14)%2=(target+40)%2 := by simp [Nat.add_mod]
  have modBound := Nat.mod_lt (target+40) (by decide : 0<2)
  have queue : middle.bus.machine.prefetch.bytes=if queued then [0x31] else [] := by
    rw [middleQueue,parity]
    by_cases even : (target+40)%2=0
    · simp [queued,even]
    · have odd : (target+40)%2=1 := by omega
      simp [queued,odd]
  have cursor : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+40+(if queued then 1 else 0)) := by
    rw [middleCursor,parity]
    by_cases even : (target+40)%2=0
    · simp [queued,even]
    · have odd : (target+40)%2=1 := by omega
      simp [queued,odd]
  obtain ⟨final,event,tailRun,tailCpu,tailCore,tailBios,arch,finalIp,ax,finalPre,finalToken,tailWords,
    memory,segments,_,naturalQueue,naturalCursor,tailReady,finalStub,finalKeyboard⟩ :=
    fullCompile_read21_source_keyboard_xor queued auxiliary world profiles haltProfile waitProfile compiled common middleKeyboard middleStub
      nextFound middleIp middleToken queue cursor rfl platform {middleReady with inputs:=rfl}
  have regs (reg : SectorLisp.X86.Reg) (notAx : reg≠.ax) : final.bus.machine.arch.regs reg=middle.bus.machine.arch.regs reg := by
    rw [arch]
    simp [fullImageXorAxArch,fullImageXorAxDataArch,ExecutionData.advance,ArithmeticBus.flagged,
      OperandBus.refresh,OperandBus.ramPlatform,SectorLisp.X86.setReg,SectorLisp.X86.setIp,notAx]
  have pending : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,Bool.false_eq_true,↓reduceIte,Nat.div_one] at middleDL ⊢
    rw [regs .dx (by decide)];exact middleDL
  have stack : final.bus.machine.arch.regs .sp=middle.bus.machine.arch.regs .sp := regs .sp (by decide)
  have saved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 := by
    rw [stack];exact (tailWords _).trans middleSaved
  have boundary : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=BitVec.ofNat 16 65528 := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments];exact middleBoundary
  exact ⟨first,rest,target,final,_,found,scanFound,nextFound,symbolEq,cell,
    RunControl.steps_trans prefixRun (.next tailRun (.refl _)),
    fullImageConsCpu_steps_trans prefixCpu (.succ tailCpu (.zero _)),
    fullImageGcArchitectureCore_steps_trans prefixCore (.succ tailCore (.zero _)),
    SectorLisp.X86.bios_execution_append prefixBios tailBios,
    by simpa [Nat.add_assoc] using finalIp,ax,(regs .di (by decide)).trans middleDI,finalToken,firstBound,pending,boundary,
    finalPre,stack.trans middleStack,saved,fun offset above bounded => (tailWords offset).trans (words offset above bounded),
    by simpa [←parity] using naturalQueue,by simpa [←parity,Nat.add_assoc] using naturalCursor,
    middleReady.trans tailReady,finalStub,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_keyboard_xor
