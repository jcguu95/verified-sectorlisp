import SlispCompiler.Correctness.FullImageTerminalEvalIngressCurrentCondTotalEvents
import SlispCompiler.Correctness.FullImageTerminalEvconInterface
import SlispCompiler.Correctness.FullImageEvalIngressCurrentCondChildResourceSourceMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImageEvalIngressCondChildSourceKeyboardBiosImplementation
import SlispCompiler.Correctness.FullImageEvconFrontierChildResourceMovingKeyboardBiosGoal
import SlispCompiler.Correctness.FullImageEvalIngressPaddedCompilerSourceMovingKeyboardBiosInterface

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000

/- The original conditional source constructor reaches its actual Evcon child
   through either real Eval ingress and every current native guard outcome.
   The child is its specific source induction hypothesis; source replay fixes
   the BIOS worlds, and source reserves retain the original max16 expression.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_eval_ingress_padded_cond_compiler_source_moving_keyboard_bios_implementation_terminal
    (ingress : FullImageEvalIngress) (auxiliary : Bool)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {input output : AssemblyConcrete.RuntimeEvalState}
    {localEnvironment clauses result : Ptr} {address limit sourceReserve spareReserve : Nat}
    {observations : List SectorLisp.X86.BiosEvent}
    {policy : AssemblyConcrete.StackPolicy} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (.atom 18,clauses))
    (source : SectorLisp.X86.RuntimeEvconPaddedResourceBudget policy limit input clauses
      localEnvironment output result observations sourceReserve)
    (compilerNames : FullImageCompilerNameFrontier image input)
    (child : FullImageCompilerNameFrontier image input →
      SectorLisp.X86.observeBiosEvents input.eval.world observations=some output.eval.world →
      FullImageEvconSourceFrontierLocalResourceMovingTerminalKeyboardBiosGoal image limit environment
        profiles haltProfile waitProfile input output clauses localEnvironment result observations
        sourceReserve input.eval.world output.eval.world)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (frontier : FullImageSourceFrontier image input) :
    FullImageEvalIngressSourceMovingTerminalKeyboardBiosImplementation ingress image input output
      (.cell address) localEnvironment result observations input.eval.world output.eval.world
      limit (15904+max 16 sourceReserve+spareReserve) environment profiles haltProfile waitProfile := by
  have erased := SectorLisp.X86.runtime_evcon_padded_resource_budget_erases source
  have lower := fullImage_evcon_keyboard_resource_reserve_lower erased
  have exactReserve : max 16 sourceReserve=sourceReserve := Nat.max_eq_right lower
  rw [exactReserve]
  have observed := fullImage_padded_evcon_source_world_observed source
  intro before keyboardCursor pre stub data keyboard entry _nativeReserve bound word platform quiet
  have bounded : address<8192 := by
    change address<input.eval.data.next at bound
    exact Nat.lt_trans bound pre.representation.runtime.evaluation.heap.capacity
  obtain ⟨final,count,events,finalCursor,run,core,bios,meaning,post,_loaded,finalKeyboard⟩ :=
    fullCompile_eval_ingress_current_cond_child_resource_source_moving_keyboard_bios_events_terminal
      ingress input.eval.world output.eval.world auxiliary profiles haltProfile waitProfile
      compiled erased observed invariant (child compilerNames observed frontier)
      pre stub keyboard data entry cell word bounded platform quiet
  exact ⟨final,count,events,finalCursor,run,core,bios,meaning,post,finalKeyboard⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_eval_ingress_padded_cond_compiler_source_moving_keyboard_bios_implementation_terminal
