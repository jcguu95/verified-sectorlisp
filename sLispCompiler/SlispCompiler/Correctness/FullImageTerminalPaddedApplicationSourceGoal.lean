import SlispCompiler.Correctness.FullImageTerminalPaddedCurrentApplicationEvents
import SlispCompiler.Correctness.FullImageTerminalGcReturnResources
import SlispCompiler.Correctness.FullImageTerminalSourceReturn
import SlispCompiler.Correctness.FullImageTerminalEvalIngressInterface
import SlispCompiler.Correctness.FullImageEvalIngressPaddedCurrentApplicationCompilerSourceMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvalIngressMovingKeyboardBiosInterface
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- The original padded application source constructor for every Eval ingress
has its actual RunControl/Core/BIOS execution and returned moving keyboard,
caller/result/environment/resources/data/firmware, using only its specific
Evlis/Apply source induction children. No full evaluator family is supplied.
Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_ingress_padded_application_compiler_source_moving_keyboard_bios_implementation_terminal
    (ingress : FullImageEvalIngress) (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input argumentsOut current : AssemblyConcrete.RuntimeEvalState}
    {node limit spareReserve evlisReserve applyReserve sourceNext : Nat}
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
    (staticBound : image.initialHeap.size≤input.eval.data.next) (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input) :
    FullImageEvalIngressSourceMovingTerminalKeyboardBiosImplementation ingress image input
      (AssemblyConcrete.runtimeCollect current sourceHeap sourceNext) (.cell node) localEnvironment sourceRoot (firstEvents++secondEvents)
      input.eval.world current.eval.world limit
      (15904+AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve+spareReserve)
      environment profiles haltProfile waitProfile := by
  intro before keyboardCursor pre stub data keyboard entry _nativeReserve expressionBound word platform quiet
  obtain ⟨final,count,events,finalCursor,run,core,bios,meaning,post,finalKeyboard⟩ :=
    fullCompile_eval_ingress_padded_current_application_compiler_source_moving_keyboard_bios_events_terminal ingress auxiliary
      profiles haltProfile waitProfile compiled cell sequenced applied notQuote notCond sourceGc gcFits gcCapacity
      compilerNames child applyChild staticBound invariant pre stub keyboard data entry word expressionBound platform quiet
  exact ⟨final,count,events,finalCursor,run,core,bios,meaning,post,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_padded_application_compiler_source_moving_keyboard_bios_implementation_terminal
