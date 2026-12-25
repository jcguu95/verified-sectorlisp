import SlispCompiler.Correctness.FullImageEvalCondDispatchKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvalCellBranchLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvalCellHeaderFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageCurrentDataFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- Actual415/header/422/424/427 reaches Evcon390 with complete RAM and BIOS
firmware unchanged. Aided by Muse Spark and Codex. -/
theorem fullCompile_runtime_cond_entry_keyboard_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {limit reserve address : Nat} {localEnvironment clauses : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (boundary : FullImageStackBoundary before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=415)
    (cell : AssemblyLisp.fetch semantic.eval (.cell address)=some (.atom 18,clauses))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell address))
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 7 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 7 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=390 ∧ final.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr clauses ∧
      SectorLisp.X86.PtrInHeap semantic.eval.data.next clauses ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      FullImageStackBoundary final.bus.machine.arch ∧
      final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ DataBytesLoaded image final.bus.machine.arch ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨header,headerEvents,headerRun,headerCore,headerBios,headerArch,post,headerCommon,headerData,headerStub,headerSP,headerMemory,headerWords,headerQuiet⟩ :=
    fullCompile_eval_cell_header_firmware_bios_events world profiles haltProfile waitProfile compiled pre stub data entry cell word platform quiet
  obtain ⟨branch,branchEvent,branchRun,branchCore,branchBios,branchArch,branchIP,branchRegs,branchSegments,branchMemory,branchFlags,branchCommon,branchWords,branchQuiet⟩ :=
    fullCompile_eval_quote_branch_live_bios_events world profiles haltProfile waitProfile compiled headerCommon post.entry platform {headerQuiet with inputs:=rfl}
  have branchEntry : branch.bus.machine.arch.ip=424 := by rw [branchIP,post.quoteFlag];rfl
  have branchAX : branch.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.atom 18) := (congrFun branchRegs .ax).trans post.functionWord
  obtain ⟨final,condEvents,condRun,condCore,condBios,condIP,condRegs,condSegments,condMemory,condZero,common,condWords,condQuiet,finalKeyboard⟩ :=
    fullCompile_eval_cond_dispatch_keyboard_bios_events world profiles haltProfile waitProfile compiled branchCommon ((keyboard.memory_frame headerMemory).memory_frame branchMemory) branchEntry platform {branchQuiet with inputs:=rfl}
  have finalIP : final.bus.machine.arch.ip=390 := by simpa [branchAX,SectorLisp.X86.encodePtr] using condIP
  have finalQuiet : FullImageGcRecursiveEventQuiet branch final := by simpa [branchAX,SectorLisp.X86.encodePtr] using condQuiet
  have allWords (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset :=
    (condWords offset).trans ((branchWords offset).trans (headerWords offset))
  have finalBoundary := boundary.ss_words (pre.dataSegment.trans pre.stackSegment.symm)
    (common.dataSegment.trans common.stackSegment.symm) allWords
  have core : SectorLisp.X86.ArchitectureCore.Steps 7 before.bus.machine.arch final.bus.machine.arch :=
    fullImageGcArchitectureCore_steps_trans (fullImageGcArchitectureCore_steps_trans headerCore (.succ branchCore (.zero _))) condCore
  have bios : SectorLisp.X86.BiosExecution 7 before.bus.machine.arch final.bus.machine.arch world world [] := by
    simpa using SectorLisp.X86.bios_execution_append (SectorLisp.X86.bios_execution_append headerBios branchBios) condBios
  have ready := (headerQuiet.toNativeReady.trans branchQuiet.toNativeReady).trans finalQuiet.toNativeReady
  have memory := condMemory.trans (branchMemory.trans headerMemory)
  exact ⟨final,_,RunControl.steps_trans (RunControl.steps_trans headerRun (.next branchRun (.refl _))) condRun,
    core,bios,finalIP,(congrFun condRegs .di).trans ((congrFun branchRegs .di).trans post.argumentWord),post.argumentBound,
    common,finalBoundary,(congrFun condRegs .sp).trans ((congrFun branchRegs .sp).trans headerSP),allWords,
    ready.fresh finalQuiet.queue finalQuiet.cursor,data.readonly memory,stub.memory_frame memory,memory,finalKeyboard⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_runtime_cond_entry_keyboard_bios_events
