import SlispCompiler.Correctness.FullImagePaddedSourceEvlisCompilerSourceMovingKeyboardBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/- Shared source/resource/world duty for every native or patched Eval ingress.
Its full mutual implementation is OPEN. Existing patched Evlis correctness
is reused via projection. Aided by Muse Spark and Codex. -/
def FullImageEvalIngressPaddedCompilerSourceMovingKeyboardBiosRefine
    (image : Image) (policy : AssemblyConcrete.StackPolicy) (limit : Nat)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∀ ingress input output expression localEnvironment result observations reserve spare,
    SectorLisp.X86.RuntimeEvalPaddedResourceBudget policy limit input expression localEnvironment output result observations reserve →
    SectorLisp.X86.RuntimeRecursiveInvariant input → FullImageSourceFrontier image input →
    FullImageCompilerNameFrontier image input →
    SectorLisp.X86.observeBiosEvents input.eval.world observations=some output.eval.world →
    FullImageEvalIngressSourceMovingKeyboardBiosImplementation ingress image input output expression localEnvironment result observations
      input.eval.world output.eval.world limit (15904+reserve+spare) environment profiles haltProfile waitProfile

theorem FullImageEvalIngressPaddedCompilerSourceMovingKeyboardBiosRefine.patched
    {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (refinement : FullImageEvalIngressPaddedCompilerSourceMovingKeyboardBiosRefine image policy limit environment profiles haltProfile waitProfile) :
    FullImageEvalPaddedCompilerSourceMovingKeyboardBiosRefine image policy limit environment profiles haltProfile waitProfile := by
  intro input output expression localEnvironment result observations reserve spare source invariant frontier names observed
  exact refinement .patched input output expression localEnvironment result observations reserve spare source invariant frontier names observed
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.FullImageEvalIngressPaddedCompilerSourceMovingKeyboardBiosRefine.patched
