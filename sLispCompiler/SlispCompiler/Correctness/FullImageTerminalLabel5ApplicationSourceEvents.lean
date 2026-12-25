import SlispCompiler.Correctness.FullImageTerminalRuntimeApplicationSourceEvents
import SlispCompiler.Correctness.FullImageTerminalGcReturnResources
import SlispCompiler.Correctness.FullImageTerminalSourceReturn
import SlispCompiler.Correctness.FullImageTerminalEvalIngressInterface
import SlispCompiler.Correctness.FullImageCompileLabel5ExecutionLiveBiosEvents
import SlispCompiler.Correctness.FullImageLabel5SourceSelection
import SlispCompiler.Correctness.FullImageEvalCellHeaderFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageApplicationBranch429KeyboardBiosEvents
import SlispCompiler.Correctness.FullImageRuntimeApplicationChildResourceSourceMovingKeyboardBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Actual label5/test/cell header and queued429
construct Apply/GC source-collected caller with firmware and original resources.
The specific source Evlis and Apply child duties remain explicit.
Aided by Muse Spark and Codex. -/
theorem fullCompile_label5_application_child_resource_source_moving_keyboard_bios_events_terminal
    (auxiliary : Bool)
    (worldBefore worldMiddle worldAfter : SectorLisp.X86.BiosWorld)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input argumentsOut current : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory}
    {node site limit spareReserve evlisReserve applyReserve sourceNext : Nat} {keyboardCursor : SectorLisp.X86.Word}
    {function arguments localEnvironment values result sourceRoot : Ptr} {sourceHeap : Heap}
    {firstEvents secondEvents : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (cell : AssemblyLisp.fetch input.eval (.cell node)=some (function,arguments))
    (sequenced : SectorLisp.X86.RuntimeEvlisResourceBudget policy limit input arguments localEnvironment argumentsOut values firstEvents evlisReserve)
    (applied : SectorLisp.X86.RuntimeApplyResourceBudget policy limit argumentsOut function values localEnvironment current result secondEvents applyReserve)
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (sourceGc : AssemblyLisp.CarFirstHeapCollect input.eval.data.next current.eval.data.heap current.eval.data.next result sourceHeap sourceNext sourceRoot)
    (gcFits : AssemblyConcrete.GcStackFits policy current result)
    (gcCapacity : ∀ tree,Represents current.eval.data.heap result tree → current.eval.data.next+tree.cells<8192)
    (firstObserved : SectorLisp.X86.observeBiosEvents worldBefore firstEvents=some worldMiddle)
    (child : FullImageEvlisLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      input argumentsOut arguments localEnvironment values firstEvents evlisReserve worldBefore worldMiddle)
    (applyChild : FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      argumentsOut current function values localEnvironment result secondEvents applyReserve worldMiddle worldAfter)
    (staticBound : image.initialHeap.size≤input.eval.data.next) (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (pre : FullImageCallPre image input before.bus.machine.arch limit
      (15904+AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch worldBefore keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (found : lookupLabel image.labels 5=.ok site) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node))
    (_expressionBound : SectorLisp.X86.PtrInHeap input.eval.data.next (.cell node))
    (nodeBound : node<8192)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch worldBefore worldAfter (firstEvents++secondEvents) ∧
      AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ input (.cell node) localEnvironment
        (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) sourceRoot (firstEvents++secondEvents) ∧
      FullImageEvalSourceTerminalFirmwareReturn image (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) before final limit
        (15904+AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve+spareReserve) localEnvironment sourceRoot ∧ FullImageKeyboardEnvironment final.bus.machine.arch worldAfter finalCursor := by
  obtain ⟨equalTarget,notSignTarget,equalFound,notSignFound,runtimeFound,routed,routeEvents,routeRun,routeCore,routeBios,
    routeArch,routeCommon,routeWords,routeQuiet⟩ :=
    fullCompile_label5_execution_live_bios_events worldBefore auxiliary profiles haltProfile waitProfile pre compiled found entry quiet.queue
      (quiet.cursor.trans entry) platform quiet.toNativeReady
  have number : 32768+4*node<65536 := by omega
  have negative : 32768≤(before.bus.machine.arch.regs .ax).toNat := by
    rw [word];simp [SectorLisp.X86.encodePtr,SectorLisp.X86.encodeCell,BitVec.toNat_ofNat,Nat.mod_eq_of_lt number]
  have nonzero : before.bus.machine.arch.regs .ax≠BitVec.ofNat 16 0 := by
    intro same;have value := congrArg BitVec.toNat same;simp only [BitVec.toNat_ofNat] at value;omega
  obtain ⟨target,count⟩ := fullImage_label5_test_source_selection before.bus.machine.arch auxiliary equalTarget notSignTarget
  simp only [nonzero,negative,ite_false,ite_true] at target count
  rw [target] at routeArch
  rw [count] at routeCore routeBios
  have routeIP : routed.bus.machine.arch.ip=415 := by rw [routeArch];rfl
  have routeWord : routed.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node) := by rw [routeArch];exact word
  have routeSP : routed.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp := by rw [routeArch];rfl
  have routeMemory : routed.bus.machine.arch.memory=before.bus.machine.arch.memory := by rw [routeArch];rfl
  have routeData : DataBytesLoaded image routed.bus.machine.arch := by intro i byte found;rw [routeMemory];exact data i byte found
  obtain ⟨header,headerEvents,headerRun,headerCore,headerBios,headerArch,headerPost,headerCommon,headerData,headerStub,headerSP,
    headerMemory,headerWords,headerQuiet⟩ :=
    fullCompile_eval_cell_header_firmware_bios_events worldBefore profiles haltProfile waitProfile compiled routeCommon
      (stub.memory_frame routeMemory) routeData routeIP cell routeWord platform {routeQuiet with inputs:=rfl}
  obtain ⟨application,branchEvents,branchRun,branchCore,branchBios,applicationPost,common,applicationData,applicationStub,
    regs,segments,memory,branchWords,branchQuiet,applicationKeyboard⟩ :=
    fullCompile_application_branch429_keyboard_bios_events worldBefore profiles haltProfile waitProfile compiled headerCommon headerStub headerData ((keyboard.memory_frame routeMemory).memory_frame headerMemory)
      headerPost.entry headerPost.functionWord headerPost.functionBound headerPost.argumentWord headerPost.argumentBound headerPost.quoteFlag
      notQuote notCond platform {headerQuiet with inputs:=rfl}
  have applicationSP : application.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp :=
    ((congrFun regs .sp).trans headerSP).trans routeSP
  obtain ⟨final,tailCount,tailEvents,finalCursor,tailRun,tailCore,tailBios,meaning,post,finalKeyboard,_dx⟩ :=
    fullCompile_runtime_application_child_resource_source_moving_keyboard_bios_events_terminal auxiliary
      worldBefore worldMiddle worldAfter profiles haltProfile waitProfile compiled cell sequenced applied notQuote notCond sourceGc gcFits gcCapacity
      firstObserved child applyChild staticBound invariant common applicationStub applicationKeyboard applicationPost applicationData platform {branchQuiet with inputs:=rfl}
  have caller : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [post.returnIP,applicationSP];exact (branchWords _).trans ((headerWords _).trans (routeWords _))
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,applicationSP]
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (post.callerWords offset (by rw [applicationSP];exact above) bounded).trans ((branchWords offset).trans ((headerWords offset).trans (routeWords offset)))
  have bios := SectorLisp.X86.bios_execution_append routeBios (SectorLisp.X86.bios_execution_append headerBios (SectorLisp.X86.bios_execution_append branchBios tailBios))
  exact ⟨final,_,_,finalCursor,RunControl.steps_trans routeRun (RunControl.steps_trans headerRun (RunControl.steps_trans branchRun tailRun)),
    fullImageGcArchitectureCore_steps_trans routeCore (fullImageGcArchitectureCore_steps_trans headerCore (fullImageGcArchitectureCore_steps_trans branchCore tailCore)),
    by simpa using bios,meaning,⟨⟨post.resultWord,post.resultBound,caller,stack,post.common,post.data,callers,
      {post.quiet with inputs:=post.quiet.inputs.trans (branchQuiet.inputs.trans (headerQuiet.inputs.trans routeQuiet.inputs))}⟩,post.firmware⟩,finalKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_label5_application_child_resource_source_moving_keyboard_bios_events_terminal
