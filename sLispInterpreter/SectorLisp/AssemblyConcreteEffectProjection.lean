import SectorLisp.AssemblyConcretePrimitiveState
import SectorLisp.AssemblyReadNames

namespace SectorLisp.AssemblyConcrete

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- Projection interface for reusing the existing four mutually recursive
evaluator relations. Complete concrete derivations must thread RuntimeEvalState
across calls; this existential projection alone does not prove that threading
or any machine conformance. -/
def projectedEffects (readerContext : AssemblyReader.ReaderContext)
    (printContext : AssemblyPrinter.PrintContext) : AssemblyLisp.PrimitiveEffects where
  read := fun semantic arguments first environment output result events =>
    ∃ st out : RuntimeEvalState, st.eval=semantic ∧ out.eval=output ∧
      ReadEffect readerContext st arguments first environment out result events
  print := fun semantic arguments first environment output result events =>
    ∃ st out : RuntimeEvalState, st.eval=semantic ∧ out.eval=output ∧
      PrintEffect printContext st arguments first environment out result events

theorem read_effect_projects {readerContext : AssemblyReader.ReaderContext}
    (printContext : AssemblyPrinter.PrintContext) {st out : RuntimeEvalState}
    {arguments first environment result : Ptr} {events : List BiosEvent}
    (effect : ReadEffect readerContext st arguments first environment out result events) :
    (projectedEffects readerContext printContext).read st.eval arguments first environment out.eval result events :=
  ⟨st,out,rfl,rfl,effect⟩

theorem print_effect_projects (readerContext : AssemblyReader.ReaderContext)
    {printContext : AssemblyPrinter.PrintContext} {st out : RuntimeEvalState}
    {arguments first environment result : Ptr} {events : List BiosEvent}
    (effect : PrintEffect printContext st arguments first environment out result events) :
    (projectedEffects readerContext printContext).print st.eval arguments first environment out.eval result events :=
  ⟨st,out,rfl,rfl,effect⟩

/-- Concrete READ carries its actual append-only table update into the next
evaluator state. This does not rely on extracting a table from EvalState. -/
theorem read_effect_metadata {context : AssemblyReader.ReaderContext}
    {st out : RuntimeEvalState} {arguments first environment result : Ptr} {events : List BiosEvent}
    (effect : ReadEffect context st arguments first environment out result events) :
    st.finish≤out.finish ∧ ∃ added : List (Nat × List Byte), out.records=st.records++added := by
  cases effect with
  | realized fetched read =>
    exact AssemblyReader.read_name_frame read

end SectorLisp.AssemblyConcrete

#print axioms SectorLisp.AssemblyConcrete.read_effect_projects
#print axioms SectorLisp.AssemblyConcrete.print_effect_projects
#print axioms SectorLisp.AssemblyConcrete.read_effect_metadata
