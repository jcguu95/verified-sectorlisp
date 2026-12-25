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
/- All eighteen original source constructors share one mutual machine
   induction. Every motive is actual Eval/Evlis/Evcon/Apply execution with
   source worlds and moving keyboard; no correctness family is a premise.
   READ retains explicit padded resources and compiler-compatible limit.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_padded_source_eval_all18_compiler_source_moving_keyboard_bios_events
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
      FullImageEvalIngressSourceMovingKeyboardBiosImplementation ingress image input output expression localEnvironment result observations
        input.eval.world output.eval.world limit (15904+reserve+spare) environment profiles haltProfile waitProfile := by
  refine SectorLisp.X86.RuntimeEvalPaddedResourceBudget.rec
    (motive_1 := fun st expression env out result events reserve _ =>
      ∀ ingress spare, SectorLisp.X86.RuntimeRecursiveInvariant st → FullImageSourceFrontier image st →
        FullImageCompilerNameFrontier image st →
        FullImageEvalIngressSourceMovingKeyboardBiosImplementation ingress image st out expression env result events
          st.eval.world out.eval.world limit (15904+reserve+spare) environment profiles haltProfile waitProfile)
    (motive_2 := fun st arguments env out result events reserve _ =>
      FullImageCompilerNameFrontier image st →
        FullImageEvlisLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
          st out arguments env result events reserve st.eval.world out.eval.world)
    (motive_3 := fun st clauses env out result events reserve _ =>
      FullImageCompilerNameFrontier image st →
        FullImageEvconSourceFrontierLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
          st out clauses env result events reserve st.eval.world out.eval.world)
    (motive_4 := fun st function arguments env out result events reserve _ =>
      FullImageCompilerNameFrontier image st →
        FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
          st out function arguments env result events reserve st.eval.world out.eval.world)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  · intro st env ingress spare _invariant _frontier _names
    exact fullCompile_eval_ingress_nil_source_moving_keyboard_bios_implementation ingress auxiliary
      profiles haltProfile waitProfile compiled rfl
  · intro st symbol env result nonzero lookup ingress spare _invariant _frontier _names
    exact fullCompile_eval_ingress_symbol_source_moving_keyboard_bios_implementation ingress auxiliary
      profiles haltProfile waitProfile compiled nonzero lookup rfl
  · intro st address arguments env value rest cell argumentCell ingress spare _invariant _frontier _names
    exact fullCompile_eval_ingress_quote_source_moving_keyboard_bios_implementation ingress auxiliary
      profiles haltProfile waitProfile compiled cell argumentCell rfl
  · intro st out address clauses env result events reserve cell conditional conditionalIH ingress spare invariant frontier names
    exact fullCompile_eval_ingress_padded_cond_compiler_source_moving_keyboard_bios_implementation ingress auxiliary
      profiles haltProfile waitProfile compiled cell conditional names (fun currentNames _ => conditionalIH currentNames) invariant frontier
  · intro st st1 st2 address function arguments env values result firstEvents secondEvents heap next root evlisReserve applyReserve
      cell notQuote notCond sequenced applied collected gcFits capacity sequencedIH appliedIH ingress spare invariant frontier names
    exact fullCompile_eval_ingress_padded_application_compiler_source_moving_keyboard_bios_implementation ingress auxiliary
      profiles haltProfile waitProfile compiled cell sequenced applied notQuote notCond collected gcFits capacity names
      (fun currentNames _ => sequencedIH currentNames) (fun currentNames _ => appliedIH currentNames) frontier invariant
  · intro st env _names
    exact fullCompile_evlis_nil_resource_moving_keyboard_bios_goal auxiliary compiled st env st.eval.world st.eval.world rfl
  · intro st st1 st2 arguments expression savedTail env value values firstEvents secondEvents headReserve tailReserve
      nonzero cell evaluated remaining capacity evaluatedIH remainingIH names
    exact fullCompile_padded_evlis_cons_compiler_source_moving_keyboard_bios_goal auxiliary compiled nonzero cell evaluated remaining capacity names
      (fun spare invariant frontier currentNames _ => evaluatedIH .patched spare invariant frontier currentNames)
      (fun currentNames _ => remainingIH currentNames)
  · intro st st1 st2 clauses clause rest test payload env predicate currentClause currentRest ignored bodyTail body bodyRest result
      firstEvents secondEvents predicateReserve bodyReserve clauseCell testCell tested positive currentCell currentFields bodyFields chosen testedIH chosenIH names
    exact fullCompile_padded_evcon_selected_compiler_source_moving_keyboard_bios_goal auxiliary compiled clauseCell testCell tested positive
      currentCell currentFields bodyFields chosen names
      (fun spare invariant frontier currentNames _ => testedIH .patched spare invariant frontier currentNames)
      (fun spare invariant frontier currentNames _ => chosenIH .native spare invariant frontier currentNames)
  · intro st st1 st2 clauses clause rest test payload env ignored tail result firstEvents secondEvents predicateReserve bodyReserve
      clauseCell testCell tested currentCell remaining testedIH remainingIH names
    exact fullCompile_padded_evcon_skipped_compiler_source_moving_keyboard_bios_goal auxiliary compiled clauseCell testCell tested currentCell remaining names
      (fun spare invariant frontier currentNames _ => testedIH .patched spare invariant frontier currentNames)
      (fun currentNames _ => remainingIH currentNames)
  · intro st data out address arguments env tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events bodyReserve functionCell parameterCell paired currentTail currentBody evaluated capacity evaluatedIH names
    exact fullCompile_apply_padded_anonymous_compiler_source_moving_keyboard_bios_goal auxiliary profiles haltProfile waitProfile compiled
      functionCell parameterCell paired currentTail currentBody evaluated capacity names
      (fun spare invariant frontier currentNames _ => evaluatedIH .native spare invariant frontier currentNames)
  · intro st out symbol arguments env function result events applyReserve kind lookup applied appliedIH names
    exact fullCompile_apply_padded_resolve_compiler_source_moving_keyboard_bios_goal auxiliary compiled kind lookup applied names
      (fun currentNames _ => appliedIH currentNames)
  · intro st symbol arguments env p tail q rest kind fields tailFields _names
    exact fullCompile_apply_padded_eq_source_resource_moving_keyboard_bios_goal (policy:=policy) auxiliary compiled
      (.eq kind fields tailFields) kind _ _ rfl
  · intro st symbol arguments env p tail q rest kind fields tailFields capacity _names
    exact fullCompile_apply_padded_cons_source_resource_moving_keyboard_bios_goal (policy:=policy) auxiliary compiled
      (.cons kind fields tailFields capacity) kind _ _ rfl
  · intro st symbol arguments env p rest kind fields _names
    exact fullCompile_apply_padded_atom_source_resource_moving_keyboard_bios_goal (policy:=policy) auxiliary compiled
      (.atom kind fields) kind _ _ rfl
  · intro st symbol arguments env p rest x y kind fields objectFields _names
    exact fullCompile_apply_padded_car_source_resource_moving_keyboard_bios_goal (policy:=policy) auxiliary compiled
      (.car kind fields objectFields) kind _ _ rfl
  · intro st symbol arguments env p rest x y kind fields objectFields _names
    exact fullCompile_apply_padded_cdr_source_resource_moving_keyboard_bios_goal (policy:=policy) auxiliary compiled
      (.cdr kind fields objectFields) kind _ _ rfl
  · intro st out symbol arguments env p rest result events kind fields fits bounds names
    exact fullCompile_apply_padded_read_compiler_source_moving_keyboard_goal auxiliary compiled
      (.read kind fields fits bounds) kind compatibleLimit names
  · intro st out symbol arguments env p rest result events kind fields fits _names
    exact fullCompile_apply_padded_print_compiler_source_moving_keyboard_bios_goal auxiliary compiled
      (.print kind fields fits) kind
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_padded_source_eval_all18_compiler_source_moving_keyboard_bios_events
