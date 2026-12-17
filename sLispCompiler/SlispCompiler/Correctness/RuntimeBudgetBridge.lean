import SlispCompiler.Correctness.Contract
import SectorLisp.X86.RuntimeBudgetSemanticFirstReturnRefinement

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

/-- The resource certificate required by the existing machine refinement.
    Unlike `RunResources`, this fixes the reader/printer semantics used by the
    verified runtime and retains the recursive representation invariant. -/
structure RuntimeRunResources (image : Image)
    (input : AssemblyConcrete.RuntimeEvalState) where
  policy : AssemblyConcrete.StackPolicy
  limit : Nat
  reserve : Nat
  output : AssemblyConcrete.RuntimeEvalState
  result : Ptr
  events : List BiosEvent
  budget : RuntimeEvalBudget policy limit input image.sourceRoot
    image.initialEnvironment output result events reserve
  invariant : RuntimeRecursiveInvariant input

/-- The full READ/PRINT/GC/application budget chain supplies strict first
    return, observed events and projected source semantics at the same result. -/
theorem runtimeRunResources_semanticFirstReturn {image : Image}
    {input : AssemblyConcrete.RuntimeEvalState}
    (readerFirmware : ReaderFirmwareEnvironment)
    (printFirmware : PrintObservedFirmwareEnvironment)
    (resources : RuntimeRunResources image input) :
    RuntimeEvalFirstReturnGoal input resources.output resources.limit
        resources.reserve image.sourceRoot image.initialEnvironment
        resources.result resources.events ∧
      RuntimeEvalObservedGoal input resources.output resources.limit
        resources.reserve image.sourceRoot image.initialEnvironment
        resources.result resources.events ∧
      AssemblyLisp.CarFirst.Eval
        (AssemblyConcrete.projectedEffects readerMachineContext ⟨0,2⟩)
        input.eval image.sourceRoot image.initialEnvironment
        resources.output.eval resources.result resources.events := by
  exact runtime_eval_budget_semantic_first_return_refines
    readerFirmware printFirmware resources.budget

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.runtimeRunResources_semanticFirstReturn
