import SlispCompiler.Correctness.FullImageCurrentDataFrame
import SlispCompiler.Correctness.FullImageEvalCondCompareBiosEvents
import SlispCompiler.Correctness.FullImageEvalCondDispatchKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvalCellBranchLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvalApplicationBranch429

/- Real runtime branch422/424/427 retains queued52 at429. The original
caller frame and both code views are preserved; the queue is not discarded.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem fullCompile_application_cond_compare_arch_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {keyboardCursor : SectorLisp.X86.Word} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor) (entry : before.bus.machine.arch.ip=424)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=fullImageNativeCmpAxArch 18 before.bus.machine.arch ∧
      final.bus.machine.arch.ip=427 ∧
      final.bus.machine.arch.flags.zero=((before.bus.machine.arch.regs .ax-18)==0) ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0x74 427 428 ∧ FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨quoteBytes,cmpBytes,condBytes,pushByte⟩ := fullCompile_eval_cell_branch_bytes compiled pre.runtimeWrites pre.codeSegment
  let final := fullImageNativeCmpAxReturned false profiles 424 18 before
  have run := fullImage_native_cmp_ax_event_step false profiles haltProfile waitProfile cmpBytes fixed (by decide)
    quiet.queue (by rw [quiet.cursor,entry];rfl) (by simp) quiet.owner platform quiet.world quiet.running quiet.noReset
    quiet.previousReset quiet.boundary quiet.idle quiet.acknowledge quiet.decision
  have core := fullImage_native_cmp_ax_returned_core false profiles 424 18 before cmpBytes entry
  have cpu := fullImage_native_cmp_ax_returned_cpu 18 false profiles 424 before cmpBytes entry
  have bios : SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] :=
    .cpu (fullImage_native_cpu_step_restrict cpu core) (.zero _ biosWorld)
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_native_cmp_ax_returned_frame profiles false 424 18 before
  have finalIP : final.bus.machine.arch.ip=427 := by rw [ip,entry];rfl
  have zero : final.bus.machine.arch.flags.zero=((before.bus.machine.arch.regs .ax-18)==0) := by
    rw [arch,fullImage_native_cmp_ax_arch];rfl
  have common := pre.readonly_control memory segments regs (by rw [arch,fullImage_native_cmp_ax_arch];rfl)
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte member;rw [memory];exact data i byte member
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  have queue := fullImage_native_cmp_ax_returned_fresh_queue profiles before 424 18 0x74 fixed (by decide) condBytes.1
  have ready := fullImage_native_cmp_ax_returned_ready false profiles 424 18 before quiet.toNativeReady
  exact ⟨final,_,run,core,bios,arch,finalIP,zero,regs,segments,memory,common,loaded,words,
    ready.queued (by simpa using queue.1) (by simpa using queue.2) finalIP,keyboard.memory_frame memory⟩

theorem fullCompile_application_branch429_keyboard_bios_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {keyboardCursor : SectorLisp.X86.Word} {localEnvironment function arguments : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor) (entry : before.bus.machine.arch.ip=422)
    (functionWord : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr function)
    (functionBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next function)
    (argumentsWord : before.bus.machine.arch.regs .di=SectorLisp.X86.encodePtr arguments)
    (argumentsBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next arguments)
    (quoteFlag : before.bus.machine.arch.flags.zero=((SectorLisp.X86.encodePtr function-12)==0))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 3 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 3 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      FullImageEvalApplicationEntryPost image semantic.eval before.bus.machine.arch final.bus.machine.arch function arguments ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImagePairlisQueuedQuiet before final 0x52 429 430 ∧ FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have different (symbol : Nat) (bounded : symbol<32768) (apart : function≠.atom symbol) :
      SectorLisp.X86.encodePtr function≠BitVec.ofNat 16 symbol := by
    intro same;apply apart
    exact SectorLisp.X86.encodePtr_injective pre.representation.runtime.evaluation.heap.capacity functionBound bounded same
  have notQuoteWord := different 12 (by decide) notQuote
  have notCondWord := different 18 (by decide) notCond
  have quoteZero : before.bus.machine.arch.flags.zero=false := by
    rw [quoteFlag];exact SectorLisp.X86.eval_subtract_beq_zero_false notQuoteWord
  obtain ⟨branch,branchEvent,branchRun,branchCore,branchBios,branchArch,branchIP,branchRegs,branchSegments,branchMemory,branchFlags,branchCommon,branchWords,branchQuiet⟩ :=
    fullCompile_eval_quote_branch_live_bios_events world profiles haltProfile waitProfile compiled pre entry platform quiet
  have branchEntry : branch.bus.machine.arch.ip=424 := by rw [branchIP,quoteZero];rfl
  have branchWord : branch.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr function := (congrFun branchRegs .ax).trans functionWord
  obtain ⟨middle,compareEvent,compareRun,compareCore,compareBios,compareArch,compareIP,compareZero,compareRegs,compareSegments,compareMemory,compareCommon,compareData,compareWords,compareQuiet,compareKeyboard⟩ :=
    fullCompile_application_cond_compare_arch_keyboard_bios_events world profiles haltProfile waitProfile compiled branchCommon
      (data.readonly branchMemory) (keyboard.memory_frame branchMemory) branchEntry platform {branchQuiet with inputs:=rfl}
  have condZero : middle.bus.machine.arch.flags.zero=false := by
    rw [compareZero,branchWord];exact SectorLisp.X86.eval_subtract_beq_zero_false notCondWord
  obtain ⟨final,condEvent,condRun,condCore,condBios,condArch,condIP,condRegs,condSegments,condMemory,condFlags,common,condWords,condQuiet,condKeyboard⟩ :=
    fullCompile_eval_cond_branch_keyboard_bios_events world profiles haltProfile waitProfile compiled compareCommon compareKeyboard compareIP platform {compareQuiet with inputs:=rfl}
  have finalIP : final.bus.machine.arch.ip=429 := by rw [condIP,condZero];rfl
  simp only [condZero,Bool.false_eq_true,↓reduceIte] at condQuiet
  have regs := condRegs.trans (compareRegs.trans branchRegs)
  have segments := condSegments.trans (compareSegments.trans branchSegments)
  have memory := condMemory.trans (compareMemory.trans branchMemory)
  have frame : SectorLisp.X86.EvalCellFrame before.bus.machine.arch final.bus.machine.arch := by
    refine ⟨memory,segments,fun reg _ _ _ => congrFun regs reg,?_,?_,?_⟩
    · rw [condFlags,compareArch,fullImage_native_cmp_ax_arch];exact congrArg (fun f => f.direction) branchFlags
    · rw [condFlags,compareArch,fullImage_native_cmp_ax_arch];exact congrArg (fun f => f.interrupt) branchFlags
    · rw [condFlags,compareArch,fullImage_native_cmp_ax_arch];exact congrArg (fun f => f.trap) branchFlags
  have post : FullImageEvalApplicationEntryPost image semantic.eval before.bus.machine.arch final.bus.machine.arch function arguments :=
    ⟨common.representation.runtime.evaluation,fullCompile_evalApplicationBranch_originalWindow compiled common.runtimeWrites,finalIP,
      (congrFun regs .ax).trans functionWord,functionBound,(congrFun regs .di).trans argumentsWord,argumentsBound,frame⟩
  have ready := (branchQuiet.toNativeReady.trans compareQuiet.toNativeReady).trans condQuiet.toNativeReady
  have returnedQuiet := ready.queued condQuiet.queue condQuiet.cursor condQuiet.entry
  exact ⟨final,_,.next branchRun (.next compareRun (.next condRun (.refl _))),
    .succ branchCore (.succ compareCore (.succ condCore (.zero _))),
    by simpa using SectorLisp.X86.bios_execution_append branchBios (SectorLisp.X86.bios_execution_append compareBios condBios),
    post,common,compareData.readonly condMemory,stub.memory_frame memory,regs,segments,memory,
    fun offset => (condWords offset).trans ((compareWords offset).trans (branchWords offset)),returnedQuiet,condKeyboard⟩

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_application_cond_compare_arch_keyboard_bios_events
#print axioms SlispCompiler.Correctness.fullCompile_application_branch429_keyboard_bios_events
