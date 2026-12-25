import SlispCompiler.Correctness.FullImageConcreteSourceWorldObserved
import SlispCompiler.Correctness.FullImageReaderCompilerFootprintInvariant
import SlispCompiler.Correctness.FullImageSourceFrontier
import SlispCompiler.Correctness.FullImageApplyChildResourceMovingKeyboardBiosGoal
import SlispCompiler.Correctness.FullImageApply334AnonymousChildResourceSourceMovingKeyboardBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Original anonymous source uses its matching native Eval induction child,
actual source worlds, current heap rereads after finite Pairlis, original max16
resources and original caller. No global successful evaluator family or machine
history is supplied. Aided by Muse Spark and Codex. -/
theorem fullCompile_apply_padded_anonymous_compiler_source_moving_keyboard_bios_goal
    (auxiliary : Bool) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit address bodyReserve : Nat}
    {semantic output : AssemblyConcrete.RuntimeEvalState} {pairedState : Lisp.State}
    {values localEnvironment result tag functionTail parameters savedBodyTail ignored bodyTail body rest extended : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (functionCell : AssemblyLisp.fetch semantic.eval (.cell address)=some (tag,functionTail))
    (parameterCell : AssemblyLisp.fetch semantic.eval functionTail=some (parameters,savedBodyTail))
    (paired : AssemblyLisp.Pairlis semantic.eval.data parameters values localEnvironment pairedState extended)
    (currentTail : AssemblyLisp.fetch (AssemblyConcrete.runtimePairlis semantic pairedState).eval functionTail=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch (AssemblyConcrete.runtimePairlis semantic pairedState).eval bodyTail=some (body,rest))
    (bodyBudget : SectorLisp.X86.RuntimeEvalPaddedResourceBudget policy limit (AssemblyConcrete.runtimePairlis semantic pairedState) body extended output result observations bodyReserve)
    (capacity : pairedState.next<8192)
    (compilerNames : FullImageCompilerNameFrontier image semantic)
    (bodyIH : ∀ spareReserve,
      SectorLisp.X86.RuntimeRecursiveInvariant (AssemblyConcrete.runtimePairlis semantic pairedState) →
      FullImageSourceFrontier image (AssemblyConcrete.runtimePairlis semantic pairedState) →
      FullImageCompilerNameFrontier image (AssemblyConcrete.runtimePairlis semantic pairedState) →
      SectorLisp.X86.observeBiosEvents semantic.eval.world observations=some output.eval.world →
      FullImageEvalIngressSourceMovingKeyboardBiosImplementation .native image (AssemblyConcrete.runtimePairlis semantic pairedState) output
        body extended result observations semantic.eval.world output.eval.world limit (15904+bodyReserve+spareReserve) environment profiles haltProfile waitProfile) :
    FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile semantic output
        (.cell address) values localEnvironment result observations (max 16 bodyReserve) semantic.eval.world output.eval.world := by
  intro spareReserve before keyboardCursor pre stub data keyboard entry functionWord valuesWord functionBound valuesBound upper staticBound invariant platform quiet
  have observed : SectorLisp.X86.observeBiosEvents semantic.eval.world observations=some output.eval.world :=
    fullImage_padded_eval_source_world_observed (input:=AssemblyConcrete.runtimePairlis semantic pairedState) bodyBudget
  have parametersBound := (SectorLisp.X86.assembly_fetch_words pre.representation.runtime.evaluation parameterCell).1.1
  obtain ⟨pairedValid,kept,_extendedLive⟩ := AssemblyLisp.assembly_pairlis_valid paired invariant.valid
    (SectorLisp.X86.ptr_in_heap_old parametersBound) (SectorLisp.X86.ptr_in_heap_old valuesBound)
    (SectorLisp.X86.ptr_in_heap_old pre.environmentBound)
  have pairedInvariant := SectorLisp.X86.runtime_recursive_invariant_transport (output:=AssemblyConcrete.runtimePairlis semantic pairedState)
    invariant pairedValid (Nat.le_refl _) rfl
  have pairedNames : FullImageCompilerNameFrontier image (AssemblyConcrete.runtimePairlis semantic pairedState) :=
    compilerNames.mono (Nat.le_refl _)
  have child := bodyIH (max 16 bodyReserve-bodyReserve+spareReserve) pairedInvariant (Nat.le_trans staticBound kept.1) pairedNames observed
  rw [show 15904+bodyReserve+(max 16 bodyReserve-bodyReserve+spareReserve)=15904+max 16 bodyReserve+spareReserve by omega] at child
  obtain ⟨final,count,events,finalCursor,run,core,bios,meaning,returnIP,returnSP,resultWord,resultBound,common,loaded,_boundary,words,resumed,firmware,finalKeyboard⟩ :=
    fullCompile_apply334_anonymous_child_resource_source_moving_keyboard_bios_events semantic.eval.world output.eval.world auxiliary profiles haltProfile waitProfile
      compiled functionCell parameterCell paired currentTail currentBody (SectorLisp.X86.runtime_eval_padded_resource_budget_erases bodyBudget) capacity child pre stub keyboard entry functionWord valuesWord
      functionBound valuesBound upper data staticBound platform quiet
  exact ⟨final,count,events,finalCursor,run,core,bios,meaning,
    FullImageApplySourceExecutionFirmwareReturn.of_call resultWord resultBound returnIP returnSP common loaded words resumed firmware,loaded,finalKeyboard⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_apply_padded_anonymous_compiler_source_moving_keyboard_bios_goal
