import SlispCompiler.Correctness.FullImageApplyReadSourceKeyboardInitialization
import SlispCompiler.Correctness.FullImageRead20SourceKeyboardBranchEntry
import SlispCompiler.Correctness.FullImageRead20SourceKeyboardTrampoline
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual twenty-one-instruction READ334-to-scanner branch entry, with true
MOV DI,CX scratch, MOV AL,DL/CMP AL,32 and true JBE/E9 from original pending.
All scheduler/resource/caller/keyboard facts refer to the SAME endpoint.
Full scanner/reader recursion remains open. Aided by Muse Spark and Codex. -/
theorem fullCompile_apply_read_source_keyboard_trampoline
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
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ first rest target next final events,
      lookupLabel image.labels 9=.ok target ∧ lookupLabel image.labels 20=.ok (target+14) ∧ lookupLabel image.labels 21=.ok next ∧
      symbol=23 ∧ AssemblyLisp.fetch semantic.eval arguments=some (first,rest) ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 21 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 21 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 21 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=(if (AssemblyConcrete.readerInput semantic).pending.toNat≤32 then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+26)) ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodeCell semantic.eval.data.next ∧
      SectorLisp.X86.TokenPrefixRep final.bus.machine.arch (32768+4*semantic.eval.data.next) [] ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next first ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .al=(AssemblyConcrete.readerInput semantic).pending ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending ∧
      SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .belowOrEqual=decide ((AssemblyConcrete.readerInput semantic).pending.toNat≤32) ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit (reserve-2) ∧ DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨first,rest,target,middle,prefixEvents,found,nextFound,symbolEq,cell,prefixRun,prefixCpu,prefixCore,prefixBios,
    middleIP,middleDI,middleToken,firstBound,middlePending,common,middleData,middleStack,middleSaved,words,
    middleQueue,middleCursor,middleReady,middleStub,middleKeyboard⟩ :=
    fullCompile_apply_read_source_keyboard_initialization auxiliary world profiles haltProfile waitProfile compiled pre stub keyboard data
      source kind functionWord argumentWord entry nativeReserve platform quiet
  let queued := decide ((target+12)%2≠0)
  have queue : middle.bus.machine.prefetch.bytes=if queued then [0x88] else [] := by
    rw [middleQueue];by_cases even : (target+12)%2=0 <;> simp [queued,even]
  have cursor : middle.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (target+14+(if queued then 1 else 0)) := by
    rw [middleCursor];by_cases even : (target+12)%2=0 <;> simp [queued,even]
  have odd : queued=true → (target+14)%2=1 := by
    intro h;have odd : (target+12)%2≠0 := of_decide_eq_true h;omega
  obtain ⟨compared,compareEvents,compareRun,compareCpu,compareCore,compareBios,same,comparedIp,al,regs,pending,below,
    comparedPre,comparedData,memory,segments,compareWords,comparedQueue,comparedCursor,comparedReady,comparedStub,comparedKeyboard⟩ :=
    fullCompile_read20_source_keyboard_branch_entry queued world profiles haltProfile waitProfile compiled common
      middleKeyboard middleStub middleData nextFound middleIP queue cursor odd platform {middleReady with inputs:=rfl}
  obtain ⟨next,final,branchEvents,keyboardFound,branchRun,branchCpu,branchCore,branchBios,finalIP,branchRegs,branchFlags,
    finalPre,finalData,branchMemory,branchSegments,branchWords,finalQuiet,finalStub,finalKeyboard⟩ :=
    fullCompile_read20_source_keyboard_trampoline world profiles haltProfile waitProfile compiled comparedPre
      comparedKeyboard comparedStub comparedData nextFound comparedIp comparedQueue comparedCursor platform {comparedReady with inputs:=rfl}
  have finalRegs : ∀ reg,reg≠.ax → final.bus.machine.arch.regs reg=middle.bus.machine.arch.regs reg := by
    intro reg apart;rw [branchRegs];exact regs reg apart
  have finalWords (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord middle.bus.machine.arch .ss offset :=
    (branchWords offset).trans (compareWords offset)
  have stack : final.bus.machine.arch.regs .sp=middle.bus.machine.arch.regs .sp := finalRegs .sp (by decide)
  have callerStack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 := stack.trans middleStack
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
  have condition : SectorLisp.X86.conditionHolds final.bus.machine.arch.flags .belowOrEqual=
      decide ((AssemblyConcrete.readerInput semantic).pending.toNat≤32) := by rw [branchFlags,below,middlePending]
  have accumulator : SectorLisp.X86.readByteReg final.bus.machine.arch .al=(AssemblyConcrete.readerInput semantic).pending := by
    simp only [SectorLisp.X86.readByteReg];rw [branchRegs];exact al.trans middlePending
  have finalPending : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=(AssemblyConcrete.readerInput semantic).pending := by
    simp only [SectorLisp.X86.readByteReg];rw [branchRegs];exact pending.trans middlePending
  have finalIp : final.bus.machine.arch.ip=(if (AssemblyConcrete.readerInput semantic).pending.toNat≤32 then BitVec.ofNat 16 next else BitVec.ofNat 16 (target+26)) := by
    rw [finalIP,below,middlePending];simp [Nat.add_assoc]
  have allCpu := fullImageConsCpu_steps_trans (fullImageConsCpu_steps_trans prefixCpu compareCpu) branchCpu
  have allCore := fullImageGcArchitectureCore_steps_trans (fullImageGcArchitectureCore_steps_trans prefixCore compareCore) branchCore
  have allBios := SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append prefixBios compareBios) branchBios
  exact ⟨first,rest,target,next,final,_,found,nextFound,keyboardFound,symbolEq,cell,
    RunControl.steps_trans (RunControl.steps_trans prefixRun compareRun) branchRun,allCpu,allCore,allBios,
    finalIp,(finalRegs .di (by decide)).trans middleDI,token,firstBound,accumulator,finalPending,condition,
    finalPre,finalData,callerStack,saved,callerWords,
    {finalQuiet with inputs:=finalQuiet.inputs.trans (comparedReady.inputs.trans middleReady.inputs)},finalStub,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_read_source_keyboard_trampoline
