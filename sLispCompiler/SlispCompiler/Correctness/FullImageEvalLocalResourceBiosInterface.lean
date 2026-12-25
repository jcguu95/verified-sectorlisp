import SlispCompiler.Correctness.FullImageEvalIngressResourceBiosInterface

/- Source-local mutual Eval duty, with actual per-child resource reserves.
It implies the previous bounded interface; no successful history is an input.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086

def FullImageEvalLocalResourceBiosRefine (image : Image) (policy : AssemblyConcrete.StackPolicy) (limit : Nat)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∀ (ingress : FullImageEvalIngress) (input output : AssemblyConcrete.RuntimeEvalState)
    (expression localEnvironment result : Ptr) (observations : List SectorLisp.X86.BiosEvent)
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld) (sourceReserve spareReserve : Nat),
    SectorLisp.X86.RuntimeEvalResourceBudget policy limit input expression localEnvironment output result observations sourceReserve →
    SectorLisp.X86.RuntimeRecursiveInvariant input →
    SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter →
    FullImageEvalIngressSourceBiosImplementation ingress image input output expression localEnvironment result observations
      worldBefore worldAfter limit (15904+sourceReserve+spareReserve) environment profiles haltProfile waitProfile

theorem fullImage_eval_local_resource_bios_refine_bounded
    {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit boundReserve minimumReserve : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (evals : FullImageEvalLocalResourceBiosRefine image policy limit environment profiles haltProfile waitProfile)
    (minimum : 15904+boundReserve≤minimumReserve) :
    FullImageEvalIngressResourceBiosRefine image policy limit boundReserve minimumReserve environment profiles haltProfile waitProfile := by
  intro ingress input output expression localEnvironment result observations worldBefore worldAfter sourceReserve reserve
    source bounded invariant observed covered
  have enough : 15904+sourceReserve≤reserve := by omega
  have same : 15904+sourceReserve+(reserve-(15904+sourceReserve))=reserve := by omega
  simpa only [same] using evals ingress input output expression localEnvironment result observations worldBefore worldAfter
    sourceReserve (reserve-(15904+sourceReserve)) source invariant observed

end SlispCompiler.Correctness
