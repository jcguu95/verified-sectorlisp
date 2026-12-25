import SlispCompiler.Correctness.FullImageEvlisSourceHeadTailBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Source-only finite Evlis with an arbitrary head predicate and explicit
source BIOS observations. The predicate can express the head source/fuel
budget; no machine state, endpoint or successful execution occurs here. -/
inductive SourceHeadEvlisDerivation
    (allowed : AssemblyConcrete.RuntimeEvalState → Ptr → Ptr → AssemblyConcrete.RuntimeEvalState → Ptr → List SectorLisp.X86.BiosEvent → Prop)
    (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext) :
    AssemblyConcrete.RuntimeEvalState → Ptr → Ptr → AssemblyConcrete.RuntimeEvalState → Ptr → List SectorLisp.X86.BiosEvent →
    SectorLisp.X86.BiosWorld → SectorLisp.X86.BiosWorld → Nat → Prop where
  | nil (semantic localEnvironment world) : SourceHeadEvlisDerivation allowed reader printer
      semantic (.atom 0) localEnvironment semantic (.atom 0) [] world world 0
  | cons {semantic headOutput middle items expression tail localEnvironment headValue tailValue
      headEvents tailEvents worldBefore worldMiddle worldAfter rounds} :
      items≠.atom 0 → AssemblyLisp.fetch semantic.eval items=some (expression,tail) →
      AssemblyConcrete.Eval reader printer semantic expression localEnvironment headOutput headValue headEvents →
      allowed semantic expression localEnvironment headOutput headValue headEvents →
      SectorLisp.X86.observeBiosEvents worldBefore headEvents=some worldMiddle →
      SourceHeadEvlisDerivation allowed reader printer headOutput tail localEnvironment middle tailValue tailEvents worldMiddle worldAfter rounds →
      SourceHeadEvlisDerivation allowed reader printer semantic items localEnvironment
        (AssemblyConcrete.runtimeAlloc middle headValue tailValue) (.cell middle.eval.data.next)
        (headEvents++tailEvents) worldBefore worldAfter (rounds+1)
/-- Erasing the source head predicate and resource index yields the complete
concrete Evlis source rule, including all head and tail observations. -/
theorem SourceHeadEvlisDerivation.source
    {allowed : AssemblyConcrete.RuntimeEvalState → Ptr → Ptr → AssemblyConcrete.RuntimeEvalState → Ptr → List SectorLisp.X86.BiosEvent → Prop}
    {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {semantic output : AssemblyConcrete.RuntimeEvalState} {items localEnvironment value : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {worldBefore worldAfter : SectorLisp.X86.BiosWorld} {rounds : Nat}
    (source : SourceHeadEvlisDerivation allowed reader printer semantic items localEnvironment output value observations worldBefore worldAfter rounds) :
    AssemblyConcrete.Evlis reader printer semantic items localEnvironment output value observations := by
  induction source with
  | nil semantic localEnvironment => exact .nil semantic localEnvironment
  | cons nonNil cell head allowed observed tail ih => exact .cons nonNil cell head ih
end SlispCompiler.Correctness
