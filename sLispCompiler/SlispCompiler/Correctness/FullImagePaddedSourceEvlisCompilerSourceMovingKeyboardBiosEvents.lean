import SlispCompiler.Correctness.FullImageEvlisNilKeyboardBiosEvents
import SlispCompiler.Correctness.FullImagePaddedEvlisConsCompilerSourceMovingKeyboardBiosGoal
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000
/- The Eval induction duty uses the actual source worlds and padded READ
resources. Arbitrary unrelated external worlds are not quantified. The full
Eval duty remains open; the following theorem proves every Evlis constructor
under that exact mutual duty. Aided by Muse Spark and Codex. -/
def FullImageEvalPaddedCompilerSourceMovingKeyboardBiosRefine
    (image : Image) (policy : AssemblyConcrete.StackPolicy) (limit : Nat)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∀ input output expression localEnvironment result observations reserve spare,
    SectorLisp.X86.RuntimeEvalPaddedResourceBudget policy limit input expression localEnvironment output result observations reserve →
    SectorLisp.X86.RuntimeRecursiveInvariant input → FullImageSourceFrontier image input →
    FullImageCompilerNameFrontier image input →
    SectorLisp.X86.observeBiosEvents input.eval.world observations=some output.eval.world →
    FullImageEvalIngressSourceMovingKeyboardBiosImplementation .patched image input output expression localEnvironment result observations
      input.eval.world output.eval.world limit (15904+reserve+spare) environment profiles haltProfile waitProfile

theorem fullCompile_padded_source_evlis_compiler_source_moving_keyboard_bios_events
    {text : String} {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (auxiliary : Bool) (compiled : Full.compile text=.ok image)
    (evals : FullImageEvalPaddedCompilerSourceMovingKeyboardBiosRefine image policy limit environment profiles haltProfile waitProfile)
    {input output : AssemblyConcrete.RuntimeEvalState} {items localEnvironment value : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {reserve : Nat}
    (source : SectorLisp.X86.RuntimeEvlisPaddedResourceBudget policy limit input items localEnvironment output value observations reserve)
    (compilerNames : FullImageCompilerNameFrontier image input) :
    FullImageEvlisLocalResourceMovingKeyboardBiosGoal image limit environment profiles haltProfile waitProfile
      input output items localEnvironment value observations reserve input.eval.world output.eval.world := by
  refine SectorLisp.X86.RuntimeEvlisPaddedResourceBudget.rec
    (motive_1 := fun _ _ _ _ _ _ _ _ => True)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      FullImageCompilerNameFrontier image st →
        FullImageEvlisLocalResourceMovingKeyboardBiosGoal image limit ‹InterruptLifecycle.Environment Memory› profiles haltProfile waitProfile
          st out arguments environment result events reserve st.eval.world out.eval.world)
    (motive_3 := fun _ _ _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source compilerNames
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intro semantic localEnvironment _
    exact fullCompile_evlis_nil_resource_moving_keyboard_bios_goal auxiliary compiled semantic localEnvironment
      semantic.eval.world semantic.eval.world rfl
  · intro semantic headOutput middle items expression tail localEnvironment headValue tailValue headEvents tailObservations headReserve tailReserve
      nonNil cell headBudget tailBudget consCapacity headIH tailIH names
    exact fullCompile_padded_evlis_cons_compiler_source_moving_keyboard_bios_goal auxiliary compiled nonNil cell headBudget tailBudget consCapacity names
      (by
        intro spare invariant frontier currentNames observedHead
        exact evals semantic headOutput expression localEnvironment headValue headEvents
          headReserve spare headBudget invariant frontier currentNames observedHead)
      (by intro currentNames _;exact tailIH currentNames)
  · intros; trivial
  · intros; trivial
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
#print axioms SlispCompiler.Correctness.fullCompile_padded_source_evlis_compiler_source_moving_keyboard_bios_events
