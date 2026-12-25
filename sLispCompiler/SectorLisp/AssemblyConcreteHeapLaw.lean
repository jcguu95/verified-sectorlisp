import SectorLisp.AssemblyConcreteEffectProjection
import SectorLisp.AssemblyReadInvariant
import SectorLisp.AssemblyEvalInvariant

namespace SectorLisp.AssemblyConcrete

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Concrete READ discharges its heap law from all three finite reader
relations. Atomic pointers below the inherited mark are transported by the
actual reader semantic frame, not an assumed primitive effect law. -/
theorem read_effect_heap_invariant {context : AssemblyReader.ReaderContext}
    {st out : RuntimeEvalState} {arguments first environment result : Ptr}
    {events : List BiosEvent} {mark : Nat}
    (effect : ReadEffect context st arguments first environment out result events)
    (valid : Lisp.Valid st.eval.data) (below : AssemblyLisp.AtomicFieldsBelow mark st.eval) :
    Lisp.Valid out.eval.data ∧ Lisp.Keeps st.eval.data out.eval.data ∧
      OldPtr out.eval.data.next result ∧ AssemblyLisp.AtomicFieldsBelow mark out.eval := by
  cases effect with
  | realized fetched read =>
    obtain ⟨outputValid,kept,live⟩ := AssemblyReader.read_heap_invariant read valid
    refine ⟨outputValid,kept,live,?_⟩
    intro symbol car cdr defined
    simp only [readerOutput] at defined
    rw [(AssemblyReader.read_heap_frame read).2.2] at defined
    exact below symbol car cdr defined

/-- Concrete PRINT changes no heap data. Its explicitly typed raw AX result
is live by the PrintBuiltin pointer bound; the exact output atomic map equals
the input map. No NIL-only restriction or primitive heap law is assumed. -/
theorem print_effect_heap_invariant {context : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {arguments first environment result : Ptr}
    {events : List BiosEvent} {mark : Nat}
    (effect : PrintEffect context st arguments first environment out result events)
    (valid : Lisp.Valid st.eval.data) (below : AssemblyLisp.AtomicFieldsBelow mark st.eval) :
    Lisp.Valid out.eval.data ∧ Lisp.Keeps st.eval.data out.eval.data ∧
      OldPtr out.eval.data.next result ∧ AssemblyLisp.AtomicFieldsBelow mark out.eval := by
  cases effect with
  | @realized output arguments first environment result events printed =>
    obtain ⟨registers,requests,execution,returned,bounded,outputEq,eventEq⟩ := printed
    subst output
    have live : OldPtr st.eval.data.next result := by
      cases result with
      | atom symbol => trivial
      | cell address => exact bounded
    exact ⟨valid,Lisp.keeps_refl _,live,below⟩

/-- The existing mutual evaluator heap theorem can now use concrete
READ/PRINT with its primitive heap-law premise proved from their finite
semantics. This supplies neither atom-range bounds nor machine/ABI resources. -/
theorem projected_primitive_heap_law (readerContext : AssemblyReader.ReaderContext)
    (printContext : AssemblyPrinter.PrintContext) :
    AssemblyLisp.PrimitiveHeapLaw (projectedEffects readerContext printContext) := by
  refine ⟨?_,?_⟩
  · intro semantic output arguments first environment result events mark effect valid argumentsLive firstLive environmentLive lower below
    obtain ⟨st,out,rfl,rfl,concrete⟩ := effect
    exact read_effect_heap_invariant concrete valid below
  · intro semantic output arguments first environment result events mark effect valid argumentsLive firstLive environmentLive lower below
    obtain ⟨st,out,rfl,rfl,concrete⟩ := effect
    exact print_effect_heap_invariant concrete valid below

end SectorLisp.AssemblyConcrete

#print axioms SectorLisp.AssemblyConcrete.read_effect_heap_invariant
#print axioms SectorLisp.AssemblyConcrete.print_effect_heap_invariant
#print axioms SectorLisp.AssemblyConcrete.projected_primitive_heap_law
