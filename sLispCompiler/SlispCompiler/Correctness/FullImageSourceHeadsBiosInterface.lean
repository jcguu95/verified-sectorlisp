import SlispCompiler.Correctness.FullImageSourceHeadEvlisDerivation
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
/-- Uniform open source head implementation obligation. A finite source/fuel
predicate and minimum reserve express its actual budget. Quantification is
over every child entry and source output/world, never a chosen machine history.
The general mutual Eval proof must discharge this contract; returning atom
and dynamic QUOTE heads have a closed instance in this round. -/
def FullImageSourceHeadsBiosRefine
    (allowed : AssemblyConcrete.RuntimeEvalState → Ptr → Ptr → AssemblyConcrete.RuntimeEvalState → Ptr → List SectorLisp.X86.BiosEvent → Prop)
    (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext) (image : Image)
    (limit minimumReserve : Nat) (environment : InterruptLifecycle.Environment Memory)
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile) : Prop :=
  ∀ (semantic output : AssemblyConcrete.RuntimeEvalState) (head localEnvironment value : Ptr)
    (observations : List SectorLisp.X86.BiosEvent) (worldBefore worldAfter : SectorLisp.X86.BiosWorld) (reserve : Nat),
    AssemblyConcrete.Eval reader printer semantic head localEnvironment output value observations →
    allowed semantic head localEnvironment output value observations →
    SectorLisp.X86.RuntimeRecursiveInvariant semantic →
    SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter → minimumReserve≤reserve →
    FullImageEvalSourceBiosImplementation image semantic output head localEnvironment value observations
      worldBefore worldAfter limit reserve environment profiles haltProfile waitProfile
end SlispCompiler.Correctness
