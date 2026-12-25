import SlispCompiler.Correctness.FullImageEvalLocalResourceKeyboardBiosInterface
import SlispCompiler.Correctness.FullImageSourceFrontier
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/- Reachable source frontier is an explicit domain of the mutual theorem.
The old stronger interface remains intact. No implementation or successful
execution is asserted by this definition. Aided by Muse Spark and Codex. -/
def FullImageEvalSourceFrontierLocalResourceKeyboardBiosRefine (image : Image) (policy : AssemblyConcrete.StackPolicy) (limit : Nat)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∀ (ingress : FullImageEvalIngress) (input output : AssemblyConcrete.RuntimeEvalState)
    (expression localEnvironment result : Ptr) (observations : List SectorLisp.X86.BiosEvent)
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld) (sourceReserve spareReserve : Nat),
    SectorLisp.X86.RuntimeEvalResourceBudget policy limit input expression localEnvironment output result observations sourceReserve →
    SectorLisp.X86.RuntimeRecursiveInvariant input →
    FullImageSourceFrontier image input →
    SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter →
    FullImageEvalIngressSourceKeyboardBiosImplementation ingress image input output expression localEnvironment result observations
      worldBefore worldAfter limit (15904+sourceReserve+spareReserve) environment profiles haltProfile waitProfile


theorem FullImageEvalLocalResourceKeyboardBiosRefine.source_frontier
    {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (old : FullImageEvalLocalResourceKeyboardBiosRefine image policy limit environment profiles haltProfile waitProfile) :
    FullImageEvalSourceFrontierLocalResourceKeyboardBiosRefine image policy limit environment profiles haltProfile waitProfile := by
  intro ingress input output expression localEnvironment result observations worldBefore worldAfter sourceReserve spareReserve source invariant frontier observed
  exact old ingress input output expression localEnvironment result observations worldBefore worldAfter sourceReserve spareReserve source invariant observed
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.FullImageEvalLocalResourceKeyboardBiosRefine.source_frontier
