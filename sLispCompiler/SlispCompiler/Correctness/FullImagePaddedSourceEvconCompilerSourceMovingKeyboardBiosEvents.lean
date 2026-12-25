import SlispCompiler.Correctness.FullImagePaddedEvconCompilerSourceMovingKeyboardBiosGoal
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- Full original Evcon source recursion with actual source worlds and padded
READ resources. The common Eval mutual duty supplies both patched predicates
and native selected bodies. No global machine-success history is assumed.
The full Eval implementation remains OPEN. Aided by Muse Spark and Codex. -/
theorem fullCompile_padded_source_evcon_compiler_source_moving_keyboard_bios_events
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {clauses localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {sourceReserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (source : SectorLisp.X86.RuntimeEvconPaddedResourceBudget policy limit input clauses localEnvironment output result observations sourceReserve)
    (compilerNames : FullImageCompilerNameFrontier image input)
    (evals : FullImageEvalIngressPaddedCompilerSourceMovingKeyboardBiosRefine image policy limit
      environment profiles haltProfile waitProfile) :
    FullImageEvconSourceFrontierLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile input output clauses localEnvironment result
      observations sourceReserve input.eval.world output.eval.world := by
  refine SectorLisp.X86.RuntimeEvconPaddedResourceBudget.rec
    (motive_1 := fun _ _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ _ => True)
    (motive_3 := fun st clauses env out result events reserve _ =>
      FullImageCompilerNameFrontier image st →
        FullImageEvconSourceFrontierLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile st out clauses env result events reserve
          st.eval.world out.eval.world)
    (motive_4 := fun _ _ _ _ _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source compilerNames
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intro st st1 st2 clauses clause rest test payload env predicate currentClause currentRest ignored bodyTail body bodyRest result
      firstEvents secondEvents predicateReserve bodyReserve clauseCell testCell tested positive currentCell currentFields bodyFields chosen testedIH chosenIH names
    exact fullCompile_padded_evcon_selected_compiler_source_moving_keyboard_bios_goal auxiliary compiled clauseCell testCell tested positive
      currentCell currentFields bodyFields chosen names
      (fun spare invariant frontier currentNames observed => evals .patched st st1 test env predicate firstEvents predicateReserve spare tested invariant frontier currentNames observed)
      (fun spare invariant frontier currentNames observed => evals .native st1 st2 body env result secondEvents bodyReserve spare chosen invariant frontier currentNames observed)
  · intro st st1 st2 clauses clause rest test payload env ignored tail result firstEvents secondEvents predicateReserve bodyReserve
      clauseCell testCell tested currentCell remaining testedIH remainingIH names
    exact fullCompile_padded_evcon_skipped_compiler_source_moving_keyboard_bios_goal auxiliary compiled clauseCell testCell tested currentCell remaining names
      (fun spare invariant frontier currentNames observed => evals .patched st st1 test env (.atom 0) firstEvents predicateReserve spare tested invariant frontier currentNames observed)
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
#print axioms SlispCompiler.Correctness.fullCompile_padded_source_evcon_compiler_source_moving_keyboard_bios_events
