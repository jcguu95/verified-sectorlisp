import SlispCompiler.Correctness.FullImageApplyReadSourceKeyboardTrampoline
import SlispCompiler.Correctness.FullImageRead20SourceKeyboardBufferGuard
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- The buffer capacity word is actual compiler-installed DS:FFFE data, not a
supplied successful guard history. Aided by Muse Spark and Codex. -/
theorem fullCompile_read20_source_buffer_boundary_word {text : String} {image : Image} {st : ArchitecturalState}
    (compiled : Full.compile text=.ok image) (data : DataBytesLoaded image st)
    (ds : st.segments .ds=BitVec.ofNat 16 image.layout.segment) :
    SectorLisp.X86.loadWord st .ds 0xfffe=BitVec.ofNat 16 65528 := by
  have members := fullCompile_heapBoundary_bytes compiled
  have low := data 65534 (BitVec.ofNat 8 0xf8) members.1
  have high := data 65535 (BitVec.ofNat 8 0xff) members.2
  have segment := (fullCompile_loaderCertificate compiled).addresses.dataSegment
  have nextAddress : SectorLisp.X86.physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65534)+1=
      SectorLisp.X86.physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65535) := by decide
  rw [segment] at low high
  change SectorLisp.X86.read16 st.memory (SectorLisp.X86.physical (st.segments .ds) (BitVec.ofNat 16 65534))=_
  rw [ds,segment]
  simp only [SectorLisp.X86.read16]
  rw [nextAddress,low,high]
  rfl
/- Actual original READ334 executes 24 instructions to STOSB when the source
pending is nonspace and its heap scratch satisfies the explicit capacity bound.
Full scanner/reader and agreed exit remain open. Aided by Muse Spark and Codex. -/
theorem fullCompile_apply_read_source_keyboard_buffer_entry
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
    (capacity : (SectorLisp.X86.encodeCell semantic.eval.data.next).toNat≤65528)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ first rest target next final events,
      lookupLabel image.labels 9=.ok target ∧ lookupLabel image.labels 20=.ok (target+14) ∧ lookupLabel image.labels 21=.ok next ∧
      symbol=23 ∧ AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 24 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 24 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 24 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 (target+38) ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodeCell semantic.eval.data.next ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch (32768+4*semantic.eval.data.next) [] ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .al=(AssemblyConcrete.readerInput semantic).pending ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve-2) ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨first,rest,target,next,middle,prefixEvents,found,scanFound,nextFound,symbolEq,cell,
    prefixRun,prefixCpu,prefixCore,prefixBios,middleIp,middleDI,middleToken,firstBound,middleAL,middleDL,_,
    common,middleData,middleStack,middleSaved,words,middleQuiet,middleStub,middleKeyboard⟩ :=
    fullCompile_apply_read_source_keyboard_trampoline auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data
      source kind functionWord argumentWord entry nativeReserve platform quiet
  have bufferEntry : middle.bus.machine.arch.ip=BitVec.ofNat 16 ((target+14)+12) := by
    simpa [show ¬(AssemblyConcrete.readerInput semantic).pending.toNat≤32 by omega,Nat.add_assoc] using middleIp
  have safe : (middle.bus.machine.arch.regs .di).toNat≤(SectorLisp.X86.loadWord middle.bus.machine.arch .ds 0xfffe).toNat := by
    rw [middleDI,fullCompile_read20_source_buffer_boundary_word compiled middleData common.dataSegment]
    exact capacity
  obtain ⟨final,events,guardRun,guardCpu,guardCore,guardBios,finalIp,regs,finalPre,finalData,_,_,finalWords,
    finalQuiet,finalStub,finalKeyboard⟩ :=
    fullCompile_read20_source_keyboard_buffer_guard world profiles haltProfile waitProfile compiled common middleKeyboard
      middleStub middleData scanFound bufferEntry safe platform {middleQuiet with inputs:=rfl}
  have stack : final.bus.machine.arch.regs .sp=middle.bus.machine.arch.regs .sp := congrFun regs .sp
  have saved : SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 := by
    rw [stack];exact (finalWords _).trans middleSaved
  have callerWords (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat)
      (bounded : offset.toNat+1<32768) :
      SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (finalWords offset).trans (words offset above bounded)
  have token : SectorLisp.X86.TokenPrefixRep final.bus.machine.arch (32768+4*semantic.eval.data.next) [] := by
    rcases middleToken with ⟨room,nonzero,contents⟩
    refine ⟨room,nonzero,?_⟩
    intro i inside;simp at inside
  have accumulator : SectorLisp.X86.readByteReg final.bus.machine.arch .al=(AssemblyConcrete.readerInput semantic).pending := by
    simp only [SectorLisp.X86.readByteReg];rw [regs];exact middleAL
  have pending : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending := by
    simp only [SectorLisp.X86.readByteReg];rw [regs];exact middleDL
  exact ⟨first,rest,target,next,final,_,found,scanFound,nextFound,symbolEq,cell,
    RunControl.steps_trans prefixRun guardRun,fullImageConsCpu_steps_trans prefixCpu guardCpu,
    fullImageGcArchitectureCore_steps_trans prefixCore guardCore,SectorLisp.X86.bios_execution_append prefixBios guardBios,
    by simpa [Nat.add_assoc] using finalIp,(congrFun regs .di).trans middleDI,token,firstBound,accumulator,pending,
    finalPre,finalData,stack.trans middleStack,saved,callerWords,
    {finalQuiet with inputs:=finalQuiet.inputs.trans middleQuiet.inputs},finalStub,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read20_source_buffer_boundary_word
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_keyboard_buffer_entry
