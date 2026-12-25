import SlispCompiler.Correctness.FullImageTerminalEvalIngressInterface
import SlispCompiler.Correctness.FullImageTerminalEvalIngressSymbolInterface
import SlispCompiler.Correctness.FullImageTerminalPaddedCondSourceGoal
import SlispCompiler.Correctness.FullImageTerminalPaddedApplicationSourceGoal
import SlispCompiler.Correctness.FullImageTerminalPaddedEvconSourceJoins
import SlispCompiler.Correctness.FullImagePaddedCompilerSourceMovingKeyboardBiosCorrectness
import SlispCompiler.Correctness.FullImageEvalIngressSymbolSourceMovingKeyboardBiosImplementation
import SlispCompiler.Correctness.FullImageEvalIngressPaddedCondCompilerSourceMovingKeyboardBiosGoal
import SlispCompiler.Correctness.FullImageEvalIngressPaddedApplicationCompilerSourceMovingKeyboardBiosGoal
import SlispCompiler.Correctness.FullImageEvlisNilKeyboardBiosEvents
import SlispCompiler.Correctness.FullImagePaddedEvconCompilerSourceMovingKeyboardBiosGoal
import SlispCompiler.Correctness.FullImageApplyPaddedAnonymousCompilerSourceMovingKeyboardBiosGoal
import SlispCompiler.Correctness.FullImageApplyPaddedResolveCompilerSourceMovingKeyboardBiosGoal
import SlispCompiler.Correctness.FullImageApplyPaddedPureCompilerSourceMovingKeyboardBiosGoal
import SlispCompiler.Correctness.FullImagePaddedReadCompilerSourceMovingKeyboardGoal
import SlispCompiler.Correctness.FullImageApplyPaddedPrintCompilerSourceMovingKeyboardBiosGoal
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- The original source induction closes terminal Eval and Evcon, with no
   correctness family premise. Lowered-SP predicate/Evlis/Apply calls reuse
   the already proved internal all18 evaluator; terminal selected body/tail
   hypotheses are derived by this induction. All original source constructors
   and native/runtime/GC/READ/PRINT paths remain covered.
   READ retains explicit padded resources and compiler-compatible limit.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_padded_source_eval_terminal_compiler_source_moving_keyboard_bios_events
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (compatibleLimit : limit≤image.layout.symbolLimit)
    {input output : AssemblyConcrete.RuntimeEvalState} {expression localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {reserve : Nat}
    (source : SectorLisp.X86.RuntimeEvalPaddedResourceBudget policy limit input expression localEnvironment output result observations reserve) :
    ∀ ingress spare, SectorLisp.X86.RuntimeRecursiveInvariant input → FullImageSourceFrontier image input →
      FullImageCompilerNameFrontier image input →
      FullImageEvalIngressSourceMovingTerminalKeyboardBiosImplementation ingress image input output expression localEnvironment result observations
        input.eval.world output.eval.world limit (15904+reserve+spare) environment profiles haltProfile waitProfile := by
  refine SectorLisp.X86.RuntimeEvalPaddedResourceBudget.rec
    (motive_1 := fun st expression env out result events reserve _ =>
      ∀ ingress spare, SectorLisp.X86.RuntimeRecursiveInvariant st → FullImageSourceFrontier image st →
        FullImageCompilerNameFrontier image st →
        FullImageEvalIngressSourceMovingTerminalKeyboardBiosImplementation ingress image st out expression env result events
          st.eval.world out.eval.world limit (15904+reserve+spare) environment profiles haltProfile waitProfile)
    (motive_2 := fun _ _ _ _ _ _ _ _ => True)
    (motive_3 := fun st clauses env out result events reserve _ =>
      FullImageCompilerNameFrontier image st →
        FullImageEvconSourceFrontierLocalResourceMovingTerminalKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
          st out clauses env result events reserve st.eval.world out.eval.world)
    (motive_4 := fun _ _ _ _ _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st env ingress spare _invariant _frontier _names
    exact fullCompile_eval_ingress_nil_source_moving_terminal_keyboard_bios_implementation ingress auxiliary
      profiles haltProfile waitProfile compiled rfl
  · intro st symbol env result nonzero lookup ingress spare _invariant _frontier _names
    exact fullCompile_eval_ingress_symbol_source_moving_terminal_keyboard_bios_implementation ingress auxiliary
      profiles haltProfile waitProfile compiled nonzero lookup rfl
  · intro st address arguments env value rest cell argumentCell ingress spare _invariant _frontier _names
    exact fullCompile_eval_ingress_quote_source_moving_terminal_keyboard_bios_implementation ingress auxiliary
      profiles haltProfile waitProfile compiled cell argumentCell rfl
  · intro st out address clauses env result events reserve cell conditional conditionalIH ingress spare invariant frontier names
    exact fullCompile_eval_ingress_padded_cond_compiler_source_moving_keyboard_bios_implementation_terminal ingress auxiliary
      profiles haltProfile waitProfile compiled cell conditional names (fun currentNames _ => conditionalIH currentNames) invariant frontier
  · intro st st1 st2 address function arguments env values result firstEvents secondEvents heap next root evlisReserve applyReserve
      cell notQuote notCond sequenced applied collected gcFits capacity sequencedIH appliedIH ingress spare invariant frontier names
    exact fullCompile_eval_ingress_padded_application_compiler_source_moving_keyboard_bios_implementation_terminal ingress auxiliary
      profiles haltProfile waitProfile compiled cell sequenced applied notQuote notCond collected gcFits capacity names
      (fun currentNames _ => fullCompile_padded_compiler_source_evlis_moving_keyboard_bios_correctness auxiliary profiles haltProfile waitProfile compiled compatibleLimit sequenced currentNames)
      (fun currentNames _ => fullCompile_padded_compiler_source_apply_moving_keyboard_bios_correctness auxiliary profiles haltProfile waitProfile compiled compatibleLimit applied currentNames) frontier invariant
  · intros; trivial
  · intros; trivial
  · intro st st1 st2 clauses clause rest test payload env predicate currentClause currentRest ignored bodyTail body bodyRest result
      firstEvents secondEvents predicateReserve bodyReserve clauseCell testCell tested positive currentCell currentFields bodyFields chosen testedIH chosenIH names
    exact fullCompile_padded_evcon_selected_compiler_source_moving_terminal_keyboard_bios_goal auxiliary compiled clauseCell testCell tested positive
      currentCell currentFields bodyFields chosen names
      (fun spare invariant frontier currentNames _ =>
        fullCompile_padded_source_eval_all18_compiler_source_moving_keyboard_bios_events auxiliary profiles haltProfile waitProfile
          compiled compatibleLimit tested .patched spare invariant frontier currentNames)
      (fun spare invariant frontier currentNames _ => chosenIH .native spare invariant frontier currentNames)
  · intro st st1 st2 clauses clause rest test payload env ignored tail result firstEvents secondEvents predicateReserve bodyReserve
      clauseCell testCell tested currentCell remaining testedIH remainingIH names
    exact fullCompile_padded_evcon_skipped_compiler_source_moving_terminal_keyboard_bios_goal auxiliary compiled clauseCell testCell tested currentCell remaining names
      (fun spare invariant frontier currentNames _ =>
        fullCompile_padded_source_eval_all18_compiler_source_moving_keyboard_bios_events auxiliary profiles haltProfile waitProfile
          compiled compatibleLimit tested .patched spare invariant frontier currentNames)
      (fun currentNames _ => remainingIH currentNames)
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_padded_source_eval_terminal_compiler_source_moving_keyboard_bios_events
