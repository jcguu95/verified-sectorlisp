import SlispCompiler.Correctness.FullImageEvalIngressSourceBiosImplementation
import SlispCompiler.Correctness.FullImageSourceHeadsBiosInterface
import SectorLisp.X86.RuntimeResourceBudget

/- Both actual ingress routes and source-local resource budgets for the open
mutual Eval proof. No selected successful execution is an input.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086

def FullImageEvalIngressResourceBiosRefine (image : Image) (policy : AssemblyConcrete.StackPolicy)
    (limit boundReserve minimumReserve : Nat) (environment : InterruptLifecycle.Environment Memory)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∀ (ingress : FullImageEvalIngress) (input output : AssemblyConcrete.RuntimeEvalState)
    (expression localEnvironment result : Ptr) (observations : List SectorLisp.X86.BiosEvent)
    (worldBefore worldAfter : SectorLisp.X86.BiosWorld) (sourceReserve reserve : Nat),
    SectorLisp.X86.RuntimeEvalResourceBudget policy limit input expression localEnvironment output result observations sourceReserve →
    sourceReserve≤boundReserve → SectorLisp.X86.RuntimeRecursiveInvariant input →
    SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter → minimumReserve≤reserve →
    FullImageEvalIngressSourceBiosImplementation ingress image input output expression localEnvironment result observations
      worldBefore worldAfter limit reserve environment profiles haltProfile waitProfile

/-- The same bounded mutual Eval duty supplies the patched source-head
interface already used by full source/resource Evlis. -/
theorem fullImage_eval_ingress_resource_bios_refine_source_heads
    {image : Image} {policy : AssemblyConcrete.StackPolicy} {limit boundReserve minimumReserve : Nat}
    {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    (evals : FullImageEvalIngressResourceBiosRefine image policy limit boundReserve minimumReserve environment profiles haltProfile waitProfile) :
    FullImageSourceHeadsBiosRefine
      (fun st expression env out result events => ∃ r, SectorLisp.X86.RuntimeEvalResourceBudget policy limit st expression env out result events r ∧ r≤boundReserve)
      SectorLisp.X86.readerMachineContext ⟨0,2⟩ image limit minimumReserve environment profiles haltProfile waitProfile := by
  intro input output expression localEnvironment result observations worldBefore worldAfter reserve source admitted invariant observed minimum
  obtain ⟨r,budget,bounded⟩ := admitted
  exact evals .patched input output expression localEnvironment result observations worldBefore worldAfter r reserve budget bounded invariant observed minimum

end SlispCompiler.Correctness
