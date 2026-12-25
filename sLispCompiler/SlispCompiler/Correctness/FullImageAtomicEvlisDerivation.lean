import SlispCompiler.Correctness.FullImageEvlisAtomicSingletonSourceBiosEvents
namespace SlispCompiler.Correctness
open SectorLisp
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/-- Finite source Evlis whose heads are source atoms. Each head Eval is a
semantic derivation, and each tail is recursively derived. This contains no
machine execution premise, bounds, successful history or fixed length limit. -/
inductive AtomicEvlisDerivation (reader : AssemblyReader.ReaderContext) (printer : AssemblyPrinter.PrintContext) :
    AssemblyConcrete.RuntimeEvalState → Ptr → Ptr → AssemblyConcrete.RuntimeEvalState → Ptr → Nat → Prop where
  | nil (semantic environment) : AtomicEvlisDerivation reader printer semantic (.atom 0) environment semantic (.atom 0) 0
  | cons {semantic middle arguments symbol tail environment headValue tailValue rounds} :
      arguments≠.atom 0 → AssemblyLisp.fetch semantic.eval arguments=some (.atom symbol,tail) →
      AssemblyConcrete.Eval reader printer semantic (.atom symbol) environment semantic headValue [] →
      AtomicEvlisDerivation reader printer semantic tail environment middle tailValue rounds →
      AtomicEvlisDerivation reader printer semantic arguments environment
        (AssemblyConcrete.runtimeAlloc middle headValue tailValue) (.cell middle.eval.data.next) (rounds+1)
theorem AtomicEvlisDerivation.source {reader printer semantic arguments environment output value rounds}
    (source : AtomicEvlisDerivation reader printer semantic arguments environment output value rounds) :
    AssemblyConcrete.Evlis reader printer semantic arguments environment output value [] := by
  induction source with
  | nil environment => exact .nil _ environment
  | cons nonNil cell head tail ih => simpa using AssemblyConcrete.Evlis.cons nonNil cell head ih
theorem AtomicEvlisDerivation.next {reader printer semantic arguments environment output value rounds}
    (source : AtomicEvlisDerivation reader printer semantic arguments environment output value rounds) :
    output.eval.data.next=semantic.eval.data.next+rounds := by
  induction source with
  | nil => simp
  | cons nonNil cell head tail ih => change _+1=_;rw [ih];omega
theorem AtomicEvlisDerivation.resultBound {reader printer semantic arguments environment output value rounds}
    (source : AtomicEvlisDerivation reader printer semantic arguments environment output value rounds) :
    SectorLisp.X86.PtrInHeap output.eval.data.next value := by
  cases source with
  | nil => change 0<32768;decide
  | cons => change _<_+1;omega
theorem AtomicEvlisDerivation.world {reader printer semantic arguments environment output value rounds}
    (source : AtomicEvlisDerivation reader printer semantic arguments environment output value rounds) :
    output.eval.world=semantic.eval.world := by
  induction source with
  | nil => rfl
  | cons nonNil cell head tail ih => exact ih

/-- The unchanged atom-head state is a consequence of source Eval inversion,
so the finite derivation accepts every source atom evaluation, rather than an
assumed effect-free machine history. -/
theorem AtomicEvlisDerivation.cons_of_eval
    {reader printer semantic headOutput middle arguments symbol tail environment headValue tailValue rounds observations}
    (nonNil : arguments≠.atom 0) (cell : AssemblyLisp.fetch semantic.eval arguments=some (.atom symbol,tail))
    (head : AssemblyConcrete.Eval reader printer semantic (.atom symbol) environment headOutput headValue observations)
    (rest : AtomicEvlisDerivation reader printer headOutput tail environment middle tailValue rounds) :
    AtomicEvlisDerivation reader printer semantic arguments environment
      (AssemblyConcrete.runtimeAlloc middle headValue tailValue) (.cell middle.eval.data.next) (rounds+1) := by
  cases head with
  | nil => exact .cons nonNil cell (.nil _ _) rest
  | symbol nonzero assoc => exact .cons nonNil cell (.symbol nonzero assoc) rest

end SlispCompiler.Correctness
