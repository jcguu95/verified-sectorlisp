import SlispCompiler.Correctness.RuntimeBudgetBridge
import SectorLisp.X86.RuntimeStackRoom
import SectorLisp.X86.ReaderSpareBytes

namespace SlispCompiler.Correctness

open SectorLisp SectorLisp.X86

/-- Machine-ready strengthening of `RunResources`.  The inherited structure
    remains the public semantic/resource summary; these additional fields are
    exactly the existing hypotheses consumed by the verified runtime
    refinement.  In particular, `instructionBound` remains only an advertised
    bound until a separate compositional machine-cost certificate is proved. -/
structure CertifiedRunResources (image : Image)
    (reader : AssemblyReader.ReaderContext)
    (printer : AssemblyPrinter.PrintContext)
    (input : AssemblyConcrete.RuntimeEvalState) (before : State)
    extends RunResources image reader printer input where
  policy : AssemblyConcrete.StackPolicy
  limit : Nat
  reserve : Nat
  budget : RuntimeEvalBudget policy limit input image.sourceRoot
    image.initialEnvironment output result events reserve
  recursive : RuntimeRecursiveInvariant input
  spare : ReaderSpareBytes before input.finish limit
  room : RuntimeStackRoom input before limit reserve
  /-- Two additional bytes cover the native entry's saved return address. -/
  entryHeadroom : RuntimeStackRoom input before limit (reserve+2)
  readerCompatible : reader = readerMachineContext
  printerCompatible : printer = ⟨0,2⟩
  readerFirmware : ReaderFirmwareEnvironment
  printFirmware : PrintObservedFirmwareEnvironment

/-- Forget the compiler-contract wrapper while retaining the exact runtime
    budget and recursive invariant used by the existing refinement theorem. -/
def CertifiedRunResources.toRuntimeRunResources
    {image : Image} {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State}
    (resources : CertifiedRunResources image reader printer input before) :
    RuntimeRunResources image input where
  policy := resources.policy
  limit := resources.limit
  reserve := resources.reserve
  output := resources.output
  result := resources.result
  events := resources.events
  budget := resources.budget
  invariant := resources.recursive

/-- The inherited concrete semantics uses the reader/printer contexts realized
    by the verified machine. -/
theorem CertifiedRunResources.semantic_machineContexts
    {image : Image} {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State}
    (resources : CertifiedRunResources image reader printer input before) :
    AssemblyConcrete.Eval readerMachineContext ⟨0,2⟩ input image.sourceRoot
      image.initialEnvironment resources.output resources.result resources.events := by
  rw [← resources.readerCompatible, ← resources.printerCompatible]
  exact resources.semantic

/-- Initial image representation and the explicit zero-byte suffix form the
    runtime's stronger spare-memory representation at the same machine state. -/
theorem CertifiedRunResources.runtimeSpareRep
    {image : Image} {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State} {world : BiosWorld}
    (resources : CertifiedRunResources image reader printer input before)
    (initial : InitialImageRep image input before world) :
    RuntimeSpareRep input before resources.limit :=
  ⟨initial.represented,resources.spare⟩

/-- Certified compiler resources directly instantiate the already-verified
    strict-first-return, observed-event and semantic refinement package. -/
theorem certifiedRunResources_semanticFirstReturn
    {image : Image} {reader : AssemblyReader.ReaderContext}
    {printer : AssemblyPrinter.PrintContext}
    {input : AssemblyConcrete.RuntimeEvalState} {before : State}
    (resources : CertifiedRunResources image reader printer input before) :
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
  exact runtimeRunResources_semanticFirstReturn
    resources.readerFirmware resources.printFirmware
    resources.toRuntimeRunResources

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.CertifiedRunResources.semantic_machineContexts
#print axioms SlispCompiler.Correctness.CertifiedRunResources.runtimeSpareRep
#print axioms SlispCompiler.Correctness.certifiedRunResources_semanticFirstReturn
