import SlispCompiler.Correctness.FullImageRead21SourceKeyboardStoreExchange
import SlispCompiler.Correctness.FullImageApplyReadSourceKeyboardBufferEntry
import SlispCompiler.Correctness.FullImageRead20StosBoundary
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
/- Actual original READ334 reaches the compiler keyboard entry in26 instructions.
Scratch capacity is an independent absolute bound. All endpoints agree on source,
resource, caller, token and keyboard. Aided by Muse Spark and Codex. -/
theorem fullCompile_apply_read_source_keyboard_natural_entry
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
      SectorLisp.X86.RuntimeCore.Steps 26 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 26 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 26 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+40) ∧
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
      final.bus.machine.prefetch.bytes=(if (target+14)%2=0 then [] else [0x31]) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+40+(if (target+14)%2=0 then 0 else 1)) ∧
      FullImageNativeEventReady before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have scratchBound : 32768+4*semantic.eval.data.next<65536 := by omega
  have encodedCapacity : (SectorLisp.X86.encodeCell semantic.eval.data.next).toNat≤65528 := by
    simpa [SectorLisp.X86.encodeCell,BitVec.toNat_ofNat,Nat.mod_eq_of_lt scratchBound] using capacity
  obtain ⟨first,rest,target,next,middle,prefixEvents,found,scanFound,_,symbolEq,cell,prefixRun,prefixCpu,prefixCore,prefixBios,
    middleIp,middleDI,middleToken,firstBound,middleAL,middleDL,common,middleData,middleStack,middleSaved,words,
    middleQuiet,middleStub,middleKeyboard⟩ :=
    fullCompile_apply_read_source_keyboard_buffer_entry auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data
      source kind functionWord argumentWord entry nativeReserve nonspace encodedCapacity platform quiet
  have destination : middle.bus.machine.arch.regs .di=BitVec.ofNat 16 ((32768+4*semantic.eval.data.next)+([] : List Byte).length) := by
    simpa [SectorLisp.X86.encodeCell] using middleDI
  have heapScratch : 32768+4*semantic.eval.data.next≤(middle.bus.machine.arch.regs .di).toNat := by
    rw [middleDI];simp [SectorLisp.X86.encodeCell,BitVec.toNat_ofNat,Nat.mod_eq_of_lt scratchBound]
  have nonzero : SectorLisp.X86.readByteReg middle.bus.machine.arch .al≠0 := by
    rw [middleAL];intro zero;have p:=congrArg BitVec.toNat zero;simp at p;omega
  obtain ⟨final,events,nextFound,storeRun,storeCpu,storeCore,storeBios,storeArch,finalIp,finalDi,_,_,regs,
    finalPre,finalToken,storeWords,_,naturalQueue,naturalCursor,finalReady,finalStub,finalKeyboard⟩ :=
    fullCompile_read21_source_keyboard_store_exchange world profiles haltProfile waitProfile compiled common middleKeyboard middleStub
      scanFound (by simpa [Nat.add_assoc] using middleIp) middleToken destination
      (by simp only [List.length_nil,Nat.add_zero];omega) nonzero heapScratch platform {middleQuiet with inputs:=rfl}
  have stack : final.bus.machine.arch.regs .sp=middle.bus.machine.arch.regs .sp := regs .sp (by decide) (by decide) (by decide)
  have saved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 := by
    rw [stack];exact (storeWords _ common.room.upper).trans middleSaved
  have callerWords (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat)
      (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (storeWords offset bounded).trans (words offset above bounded)
  have token : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch (32768+4*semantic.eval.data.next)
      [(AssemblyConcrete.readerInput semantic).pending] := by simpa [List.nil_append,middleAL] using finalToken
  have pending : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,Bool.false_eq_true,↓reduceIte,Nat.div_one] at middleDL ⊢
    rw [regs .dx (by decide) (by decide) (by decide)];exact middleDL
  have boundary : SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=BitVec.ofNat 16 65528 := by
    rw [storeArch,fullImage_read20_store_exchange_boundary_word compiled common (by rw [middleDI];exact encodedCapacity),
      fullCompile_read20_source_buffer_boundary_word compiled middleData common.dataSegment]
  exact ⟨first,rest,target,final,_,found,scanFound,by simpa [Nat.add_assoc] using nextFound,symbolEq,cell,
    RunControl.steps_trans prefixRun storeRun,fullImageConsCpu_steps_trans prefixCpu storeCpu,
    fullImageGcArchitectureCore_steps_trans prefixCore storeCore,SectorLisp.X86.bios_execution_append prefixBios storeBios,
    by simpa [Nat.add_assoc] using finalIp,by rw [finalDi,middleDI],token,firstBound,pending,boundary,
    finalPre,stack.trans middleStack,saved,callerWords,naturalQueue,by simpa [Nat.add_assoc] using naturalCursor,
    {finalReady with inputs:=finalReady.inputs.trans middleQuiet.inputs},finalStub,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_keyboard_natural_entry
