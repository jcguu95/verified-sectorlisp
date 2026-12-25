import SlispCompiler.Correctness.FullImageTerminalPaddedDynamicApplicationEvents
import SlispCompiler.Correctness.FullImageTerminalEvalIngressOriginalApplicationEvents
import SlispCompiler.Correctness.FullImageTerminalGcReturnResources
import SlispCompiler.Correctness.FullImageTerminalSourceReturn
import SlispCompiler.Correctness.FullImageTerminalEvalIngressInterface
import SlispCompiler.Correctness.FullImageEvalIngressOriginalCurrentApplicationChildResourceSourceMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvalIngressPaddedDynamicApplicationCompilerSourceMovingKeyboardBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Every original/dynamic current-heap application for either Eval ingress
uses its matching moving Evlis/Apply induction children, actual source worlds,
current source fields and unchanged applicationStackReserve. Original native
accepted guards and rejected label5 paths are reused. Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_ingress_padded_original_current_application_compiler_source_moving_keyboard_bios_events_terminal
    (ingress : FullImageEvalIngress) (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input argumentsOut current : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node limit spareReserve evlisReserve applyReserve sourceNext : Nat} {keyboardCursor : SectorLisp.X86.Word}
    {function arguments localEnvironment values result sourceRoot : Ptr} {sourceHeap : Heap}
    {firstEvents secondEvents : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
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
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch input.eval.world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node))
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final count events finalCursor,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch input.eval.world current.eval.world (firstEvents++secondEvents) ∧
      AssemblyConcrete.Eval SectorLisp.X86.readerMachineContext ⟨0,2⟩ input (.cell node) localEnvironment
        (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) sourceRoot (firstEvents++secondEvents) ∧
      FullImageEvalSourceTerminalFirmwareReturn image (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) before final limit
        (15904+AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve+spareReserve) localEnvironment sourceRoot ∧ FullImageKeyboardEnvironment final.bus.machine.arch current.eval.world finalCursor := by
  have firstObserved := fullImage_padded_evlis_source_world_observed sequenced
  have secondObserved := fullImage_padded_apply_source_world_observed applied
  have sourceEvlis := SectorLisp.X86.runtime_evlis_padded_resource_budget_erases sequenced
  have sourceApply := SectorLisp.X86.runtime_apply_padded_resource_budget_erases applied
  have meaningEvlis := AssemblyConcrete.evlis_stack_budget_erases (SectorLisp.X86.runtime_evlis_resource_budget_erases sourceEvlis)
  exact fullCompile_eval_ingress_original_current_application_child_resource_source_moving_keyboard_bios_events_terminal ingress auxiliary
    input.eval.world argumentsOut.eval.world current.eval.world profiles haltProfile waitProfile compiled nodeBound cell sourceEvlis sourceApply notQuote notCond
    sourceGc gcFits gcCapacity firstObserved (child compilerNames firstObserved) (applyChild (compilerNames.evlis meaningEvlis) secondObserved)
    staticBound invariant pre stub keyboard data entry word platform quiet

theorem fullCompile_eval_ingress_padded_current_application_compiler_source_moving_keyboard_bios_events_terminal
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
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch input.eval.world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (ingress.offset image))
    (word : before.bus.machine.arch.regs .ax=SectorLisp.X86.encodePtr (.cell node))
    (expressionBound : SectorLisp.X86.PtrInHeap input.eval.data.next (.cell node))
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
  by_cases original : node<image.initialHeap.size
  · exact fullCompile_eval_ingress_padded_original_current_application_compiler_source_moving_keyboard_bios_events_terminal ingress auxiliary
      profiles haltProfile waitProfile compiled original cell sequenced applied notQuote notCond
      sourceGc gcFits gcCapacity compilerNames child applyChild staticBound invariant pre stub keyboard data entry word platform quiet
  · exact fullCompile_eval_ingress_padded_dynamic_application_compiler_source_moving_keyboard_bios_events_terminal ingress auxiliary
      profiles haltProfile waitProfile compiled cell sequenced applied notQuote notCond
      sourceGc gcFits gcCapacity compilerNames child applyChild staticBound invariant pre stub data keyboard entry word expressionBound
      (by omega) platform quiet
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_padded_original_current_application_compiler_source_moving_keyboard_bios_events_terminal
#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_padded_current_application_compiler_source_moving_keyboard_bios_events_terminal
