import SlispCompiler.Correctness.FullImagePaddedAll18CompilerSourceMovingKeyboardBiosEvents
import SlispCompiler.Correctness.FullImagePaddedSourceEvconCompilerSourceMovingKeyboardBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 4000000
/- Export the closed common source interfaces. Previously conditional Evlis
   and Evcon proofs receive the proved all18 evaluator, not a supplied
   successful family. Apply has its original nine constructors, using the
   proved native evaluator for the specific anonymous body.
   Aided by Muse Spark and Codex. -/
theorem fullCompile_padded_compiler_source_eval_ingress_moving_keyboard_bios_correctness
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (compatibleLimit : limit≤image.layout.symbolLimit) :
    FullImageEvalIngressPaddedCompilerSourceMovingKeyboardBiosRefine image policy limit environment profiles haltProfile waitProfile := by
  intro ingress input output expression localEnvironment result observations reserve spare source invariant frontier names _observed
  exact fullCompile_padded_source_eval_all18_compiler_source_moving_keyboard_bios_events auxiliary profiles haltProfile waitProfile
    compiled compatibleLimit source ingress spare invariant frontier names

theorem fullCompile_padded_compiler_source_evlis_moving_keyboard_bios_correctness
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (compatibleLimit : limit≤image.layout.symbolLimit)
    {input output : AssemblyConcrete.RuntimeEvalState} {items localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {reserve : Nat}
    (source : SectorLisp.X86.RuntimeEvlisPaddedResourceBudget policy limit input items localEnvironment output result observations reserve)
    (names : FullImageCompilerNameFrontier image input) :
    FullImageEvlisLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      input output items localEnvironment result observations reserve input.eval.world output.eval.world := by
  exact fullCompile_padded_source_evlis_compiler_source_moving_keyboard_bios_events auxiliary compiled
    (fullCompile_padded_compiler_source_eval_ingress_moving_keyboard_bios_correctness auxiliary profiles haltProfile waitProfile compiled compatibleLimit).patched source names

theorem fullCompile_padded_compiler_source_evcon_moving_keyboard_bios_correctness
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (compatibleLimit : limit≤image.layout.symbolLimit)
    {input output : AssemblyConcrete.RuntimeEvalState} {clauses localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {reserve : Nat}
    (source : SectorLisp.X86.RuntimeEvconPaddedResourceBudget policy limit input clauses localEnvironment output result observations reserve)
    (names : FullImageCompilerNameFrontier image input) :
    FullImageEvconSourceFrontierLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      input output clauses localEnvironment result observations reserve input.eval.world output.eval.world := by
  exact fullCompile_padded_source_evcon_compiler_source_moving_keyboard_bios_events auxiliary profiles haltProfile waitProfile compiled source names
    (fullCompile_padded_compiler_source_eval_ingress_moving_keyboard_bios_correctness auxiliary profiles haltProfile waitProfile compiled compatibleLimit)

theorem fullCompile_padded_compiler_source_apply_moving_keyboard_bios_correctness
    (auxiliary : Bool) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image) (compatibleLimit : limit≤image.layout.symbolLimit)
    {input output : AssemblyConcrete.RuntimeEvalState} {function arguments localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {reserve : Nat}
    (source : SectorLisp.X86.RuntimeApplyPaddedResourceBudget policy limit input function arguments localEnvironment output result observations reserve)
    (names : FullImageCompilerNameFrontier image input) :
    FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      input output function arguments localEnvironment result observations reserve input.eval.world output.eval.world := by
  refine SectorLisp.X86.RuntimeApplyPaddedResourceBudget.rec
    (motive_1 := fun _ _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ _ _ => True)
    (motive_4 := fun st function arguments env out result events reserve _ =>
      FullImageCompilerNameFrontier image st →
        FullImageApplyLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
          st out function arguments env result events reserve st.eval.world out.eval.world)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source names
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intro st data out address arguments env tag functionTail parameters savedBodyTail ignored bodyTail body rest
      extended result events bodyReserve functionCell parameterCell paired currentTail currentBody evaluated capacity _evaluatedIH currentNames
    exact fullCompile_apply_padded_anonymous_compiler_source_moving_keyboard_bios_goal auxiliary profiles haltProfile waitProfile compiled
      functionCell parameterCell paired currentTail currentBody evaluated capacity currentNames
      (fun spare invariant frontier bodyNames _ =>
        fullCompile_padded_source_eval_all18_compiler_source_moving_keyboard_bios_events auxiliary profiles haltProfile waitProfile
          compiled compatibleLimit evaluated .native spare invariant frontier bodyNames)
  · intro st out symbol arguments env function result events applyReserve kind lookup applied appliedIH currentNames
    exact fullCompile_apply_padded_resolve_compiler_source_moving_keyboard_bios_goal auxiliary compiled kind lookup applied currentNames
      (fun bodyNames _ => appliedIH bodyNames)
  · intro st symbol arguments env p tail q rest kind fields tailFields _currentNames
    exact fullCompile_apply_padded_eq_source_resource_moving_keyboard_bios_goal (policy:=policy) auxiliary compiled
      (.eq kind fields tailFields) kind _ _ rfl
  · intro st symbol arguments env p tail q rest kind fields tailFields capacity _currentNames
    exact fullCompile_apply_padded_cons_source_resource_moving_keyboard_bios_goal (policy:=policy) auxiliary compiled
      (.cons kind fields tailFields capacity) kind _ _ rfl
  · intro st symbol arguments env p rest kind fields _currentNames
    exact fullCompile_apply_padded_atom_source_resource_moving_keyboard_bios_goal (policy:=policy) auxiliary compiled
      (.atom kind fields) kind _ _ rfl
  · intro st symbol arguments env p rest x y kind fields objectFields _currentNames
    exact fullCompile_apply_padded_car_source_resource_moving_keyboard_bios_goal (policy:=policy) auxiliary compiled
      (.car kind fields objectFields) kind _ _ rfl
  · intro st symbol arguments env p rest x y kind fields objectFields _currentNames
    exact fullCompile_apply_padded_cdr_source_resource_moving_keyboard_bios_goal (policy:=policy) auxiliary compiled
      (.cdr kind fields objectFields) kind _ _ rfl
  · intro st out symbol arguments env p rest result events kind fields fits bounds currentNames
    exact fullCompile_apply_padded_read_compiler_source_moving_keyboard_goal auxiliary compiled
      (.read kind fields fits bounds) kind compatibleLimit currentNames
  · intro st out symbol arguments env p rest result events kind fields fits _currentNames
    exact fullCompile_apply_padded_print_compiler_source_moving_keyboard_bios_goal auxiliary compiled
      (.print kind fields fits) kind
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_padded_compiler_source_eval_ingress_moving_keyboard_bios_correctness
#print axioms SlispCompiler.Correctness.fullCompile_padded_compiler_source_evlis_moving_keyboard_bios_correctness
#print axioms SlispCompiler.Correctness.fullCompile_padded_compiler_source_evcon_moving_keyboard_bios_correctness
#print axioms SlispCompiler.Correctness.fullCompile_padded_compiler_source_apply_moving_keyboard_bios_correctness
