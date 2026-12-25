import SlispCompiler.Correctness.FullImageTerminalPaddedRuntimeApplicationEvents
import SlispCompiler.Correctness.FullImageTerminalGcReturnResources
import SlispCompiler.Correctness.FullImageTerminalSourceReturn
import SlispCompiler.Correctness.FullImageTerminalEvalIngressInterface
import SlispCompiler.Correctness.FullImageEvalIngressDynamicCellHeaderFirmwareBiosEvents
import SlispCompiler.Correctness.FullImageApplicationBranch429KeyboardBiosEvents
import SlispCompiler.Correctness.FullImagePaddedRuntimeApplicationCompilerSourceMovingKeyboardBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
/- Both actual Eval ingresses, dynamic dispatch miss/header and queued429 thread the moving cursor and actual source worlds;
construct Apply/GC source-collected caller with firmware and original resources.
The specific source Evlis and Apply child duties remain explicit.
Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_ingress_padded_dynamic_application_compiler_source_moving_keyboard_bios_events_terminal
    (ingress : FullImageEvalIngress) (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input argumentsOut current : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory}
    {node limit spareReserve evlisReserve applyReserve sourceNext : Nat} {keyboardCursor : SectorLisp.X86.Word}
    {function arguments localEnvironment values result sourceRoot : Ptr} {sourceHeap : Heap}
    {firstEvents secondEvents : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (cell : AssemblyLisp.fetch input.eval (.cell node)=some (function,arguments))
    (sequenced : SectorLisp.X86.RuntimeEvlisPaddedResourceBudget policy limit input arguments localEnvironment argumentsOut values firstEvents evlisReserve)
    (applied : SectorLisp.X86.RuntimeApplyPaddedResourceBudget policy limit argumentsOut function values localEnvironment current result secondEvents applyReserve)
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (sourceGc : AssemblyLisp.CarFirstHeapCollect input.eval.data.next current.eval.data.heap current.eval.data.next result sourceHeap sourceNext sourceRoot)
    (gcFits : AssemblyConcrete.GcStackFits policy current result)
    (gcCapacity : ∀ tree,Represents current.eval.data.heap result tree → current.eval.data.next+tree.cells<8192)
    (compilerNames : FullImageCompilerNameFrontier image input)
    (child : FullImageCompilerNameFrontier image input →
      SectorLisp.X86.observeBiosEvents input.eval.world firstEvents=some argumentsOut.eval.world →
      FullImageEvlisLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      input argumentsOut arguments localEnvironment values firstEvents evlisReserve input.eval.world argumentsOut.eval.world)
    (applyChild : FullImageCompilerNameFrontier image argumentsOut →
      SectorLisp.X86.observeBiosEvents argumentsOut.eval.world secondEvents=some current.eval.world →
      FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      argumentsOut current function values localEnvironment result secondEvents applyReserve argumentsOut.eval.world current.eval.world)
    (staticBound : image.initialHeap.size≤input.eval.data.next) (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (pre : FullImageCallPre image input before.bus.machine.arch limit
      (15904+AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve+spareReserve) localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch input.eval.world keyboardCursor)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node))
    (expressionBound : SectorLisp.X86.PtrInHeap input.eval.data.next (.cell node))
    (dynamic : image.initialHeap.size≤node)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch input.eval.world current.eval.world (firstEvents++secondEvents) ∧
      AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ input (.cell node) localEnvironment
        (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) sourceRoot (firstEvents++secondEvents) ∧
      FullImageEvalSourceTerminalFirmwareReturn image (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) before final limit
        (15904+AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve+spareReserve) localEnvironment sourceRoot ∧ FullImageKeyboardEnvironment final.bus.machine.arch current.eval.world finalCursor := by
  have boundary := fullCompile_initial_stack_boundary compiled data pre.dataSegment
  have bounded : node<8192 := by
    have := pre.representation.runtime.evaluation.heap.capacity
    change node<input.eval.data.next at expressionBound
    omega
  obtain ⟨header,dispatchCount,headerEvents,headerRun,headerCore,headerBios,headerObserved,headerIP,functionWord,functionBound,
    argumentsWord,argumentsBound,quoteFlag,headerCommon,headerBoundary,headerSP,headerWords,headerQuiet,headerData,headerStub,headerMemory⟩ :=
    fullCompile_eval_ingress_dynamic_cell_header_firmware_bios_events ingress input.eval.world auxiliary profiles haltProfile waitProfile
      compiled pre stub data boundary entry (by omega) cell word dynamic bounded platform quiet
  obtain ⟨application,branchEvents,branchRun,branchCore,branchBios,applicationPost,common,applicationData,applicationStub,
    regs,segments,memory,branchWords,branchQuiet,applicationKeyboard⟩ :=
    fullCompile_application_branch429_keyboard_bios_events input.eval.world profiles haltProfile waitProfile compiled headerCommon headerStub headerData (keyboard.memory_frame headerMemory)
      headerIP functionWord functionBound argumentsWord argumentsBound quoteFlag
      notQuote notCond platform {headerQuiet with inputs:=rfl}
  have applicationSP : application.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp :=
    (congrFun regs .sp).trans headerSP
  obtain ⟨final,tailCount,tailEvents,finalCursor,tailRun,tailCore,tailBios,meaning,post,finalKeyboard,_dx,_names,_finalInvariant,_value⟩ :=
    fullCompile_padded_runtime_application_compiler_source_moving_terminal_keyboard_bios_events auxiliary
      profiles haltProfile waitProfile compiled cell sequenced applied notQuote notCond sourceGc gcFits gcCapacity
      compilerNames child applyChild staticBound invariant common applicationStub applicationKeyboard applicationPost applicationData platform {branchQuiet with inputs:=rfl}
  have caller : final.bus.machine.arch.ip=SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
    rw [post.returnIP,applicationSP];exact (branchWords _).trans (headerWords _)
  have stack : final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp+2 := by rw [post.returnSP,applicationSP]
  have callers (offset : Word) (above : (before.bus.machine.arch.regs .sp).toNat≤offset.toNat) (bounded : offset.toNat+1<32768) :=
    (post.callerWords offset (by rw [applicationSP];exact above) bounded).trans ((branchWords offset).trans (headerWords offset))
  have bios := SectorLisp.X86.bios_execution_append headerBios (SectorLisp.X86.bios_execution_append branchBios tailBios)
  exact ⟨final,_,_,finalCursor,RunControl.steps_trans headerRun (RunControl.steps_trans branchRun tailRun),
    fullImageGcArchitectureCore_steps_trans headerCore (fullImageGcArchitectureCore_steps_trans branchCore tailCore),
    by simpa using bios,meaning,⟨⟨post.resultWord,post.resultBound,caller,stack,post.common,post.data,callers,
      {post.quiet with inputs:=post.quiet.inputs.trans (branchQuiet.inputs.trans headerQuiet.inputs)}⟩,post.firmware⟩,finalKeyboard⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_padded_dynamic_application_compiler_source_moving_keyboard_bios_events_terminal
