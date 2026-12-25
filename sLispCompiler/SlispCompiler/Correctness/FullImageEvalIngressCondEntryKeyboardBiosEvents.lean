import SlispCompiler.Correctness.FullImageEvalIngressDynamicCellHeaderFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageEvalCellBranchLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvalCondDispatchKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageCurrentDataFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Both actual dynamic COND ingresses reach Evcon390 with complete RAM and
loaded firmware unchanged. Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_ingress_dynamic_cond_entry_keyboard_bios_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory}
    {limit reserve address : Nat} {localEnvironment clauses : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (ingress : FullImageEvalIngress) (biosWorld : SectorLisp.X86.BiosWorld) (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (boundary : FullImageStackBoundary before.bus.machine.arch) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image))
    (nativeReserve : 15904≤reserve)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 18,clauses))
    (expressionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address))
    (dynamic : image.initialHeap.size≤address) (bounded : address<8192)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final dispatchCount events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (ingress.guardCount+dispatchCount+13) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (ingress.guardCount+dispatchCount+13) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      SectorLisp.X86.observeBiosEvents biosWorld []=some biosWorld ∧
      final.bus.machine.arch.ip=390 ∧
      final.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom 18) ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next (.atom 18) ∧
      final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next clauses ∧
      final.bus.machine.arch.flags.zero=true ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      FullImageStackBoundary final.bus.machine.arch ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ DataBytesLoaded image final.bus.machine.arch ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  obtain ⟨header,dispatchCount,headerEvents,headerRun,headerCore,headerBios,headerObserved,headerIP,functionWord,functionBound,
    argumentWord,argumentBound,quoteFlag,common,headerBoundary,sp,headerWords,headerQuiet,headerData,headerStub,headerMemory⟩ :=
    fullCompile_eval_ingress_dynamic_cell_header_firmware_bios_events ingress biosWorld auxiliary profiles haltProfile waitProfile compiled
      pre stub data boundary entry nativeReserve cell expressionWord dynamic bounded platform quiet
  obtain ⟨middle,branchEvent,branchRun,branchCore,branchBios,branchArch,branchIP,branchRegs,branchSegments,branchMemory,branchFlags,branchCommon,branchWords,branchQuiet⟩ :=
    fullCompile_eval_quote_branch_live_bios_events biosWorld profiles haltProfile waitProfile compiled common headerIP platform {headerQuiet with inputs:=rfl}
  have middleEntry : middle.bus.machine.arch.ip=424 := by rw [branchIP,quoteFlag];rfl
  have middleAX : middle.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom 18) := (congrFun branchRegs .ax).trans functionWord
  obtain ⟨final,tailEvents,tailRun,tailCore,tailBios,tailIP,regs,segments,memory,zero,finalCommon,finalWords,tailQuiet,finalKeyboard⟩ :=
    fullCompile_eval_cond_dispatch_keyboard_bios_events biosWorld profiles haltProfile waitProfile compiled branchCommon ((keyboard.memory_frame headerMemory).memory_frame branchMemory) middleEntry platform {branchQuiet with inputs:=rfl}
  have finalIP : final.bus.machine.arch.ip=390 := by simpa [middleAX,SectorLisp.X86.encodePtr] using tailIP
  have finalZero : final.bus.machine.arch.flags.zero=true := by simpa [middleAX,SectorLisp.X86.encodePtr] using zero
  have finalQuiet : FullImageGcRecursiveEventQuiet middle final := by simpa [middleAX,SectorLisp.X86.encodePtr] using tailQuiet
  have allWords (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (finalWords offset).trans ((branchWords offset).trans (headerWords offset))
  have finalBoundary := boundary.ss_words (pre.dataSegment.trans pre.stackSegment.symm) (finalCommon.dataSegment.trans finalCommon.stackSegment.symm) allWords
  have core := fullImageGcArchitectureCore_steps_trans (fullImageGcArchitectureCore_steps_trans headerCore (.succ branchCore (.zero _))) tailCore
  have bios := SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append headerBios branchBios) tailBios
  have count : (ingress.guardCount+dispatchCount+10+1)+2=ingress.guardCount+dispatchCount+13 := by omega
  rw [count] at core bios
  have completeBios : SectorLisp.X86.BiosExecution (ingress.guardCount+dispatchCount+13) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by simpa using bios
  have ready := (headerQuiet.toNativeReady.trans branchQuiet.toNativeReady).trans finalQuiet.toNativeReady
  have finalMemory := memory.trans (branchMemory.trans headerMemory)
  exact ⟨final,dispatchCount,_,RunControl.steps_trans (RunControl.steps_trans headerRun (.next branchRun (.refl _))) tailRun,core,completeBios,
    SectorLisp.X86.bios_execution_observed completeBios,finalIP,(congrFun regs .ax).trans middleAX,functionBound,
    (congrFun regs .di).trans ((congrFun branchRegs .di).trans argumentWord),argumentBound,finalZero,finalCommon,finalBoundary,
    (congrFun regs .sp).trans ((congrFun branchRegs .sp).trans sp),allWords,ready.fresh finalQuiet.queue finalQuiet.cursor,
    data.readonly finalMemory,stub.memory_frame finalMemory,finalMemory,finalKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_dynamic_cond_entry_keyboard_bios_events
