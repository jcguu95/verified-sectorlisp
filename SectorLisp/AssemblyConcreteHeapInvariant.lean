import SectorLisp.AssemblyConcreteHeapLaw
import SectorLisp.AssemblyConcreteEvalProjection
import SectorLisp.AssemblyCarFirstInvariant

namespace SectorLisp.AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The complete concrete Eval semantics inherits heap validity, old
identity preservation and live results with READ/PRINT laws proved internally.
Physical memory representation, atom range and execution resources stay separate. -/
theorem eval_heap_invariant {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} (mark : Nat) {st out : RuntimeEvalState}
    {expression environment result : Ptr} {events : List X86.BiosEvent}
    (run : Eval readerContext printContext st expression environment out result events) :
    Lisp.Valid st.eval.data → OldPtr st.eval.data.next expression → OldPtr st.eval.data.next environment →
    mark≤st.eval.data.next → AssemblyLisp.AtomicFieldsBelow mark st.eval →
      Lisp.Valid out.eval.data ∧ Lisp.Keeps st.eval.data out.eval.data ∧
        OldPtr out.eval.data.next result ∧ AssemblyLisp.AtomicFieldsBelow mark out.eval :=
  AssemblyLisp.CarFirst.eval_heap_invariant (projected_primitive_heap_law readerContext printContext) mark (eval_projects run)

/-- The complete concrete Evlis semantics inherits heap validity, old
identity preservation and live results with READ/PRINT laws proved internally.
Physical memory representation, atom range and execution resources stay separate. -/
theorem evlis_heap_invariant {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} (mark : Nat) {st out : RuntimeEvalState}
    {arguments environment result : Ptr} {events : List X86.BiosEvent}
    (run : Evlis readerContext printContext st arguments environment out result events) :
    Lisp.Valid st.eval.data → OldPtr st.eval.data.next arguments → OldPtr st.eval.data.next environment →
    mark≤st.eval.data.next → AssemblyLisp.AtomicFieldsBelow mark st.eval →
      Lisp.Valid out.eval.data ∧ Lisp.Keeps st.eval.data out.eval.data ∧
        OldPtr out.eval.data.next result ∧ AssemblyLisp.AtomicFieldsBelow mark out.eval :=
  AssemblyLisp.CarFirst.evlis_heap_invariant (projected_primitive_heap_law readerContext printContext) mark (evlis_projects run)

/-- The complete concrete Evcon semantics inherits heap validity, old
identity preservation and live results with READ/PRINT laws proved internally.
Physical memory representation, atom range and execution resources stay separate. -/
theorem evcon_heap_invariant {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} (mark : Nat) {st out : RuntimeEvalState}
    {clauses environment result : Ptr} {events : List X86.BiosEvent}
    (run : Evcon readerContext printContext st clauses environment out result events) :
    Lisp.Valid st.eval.data → OldPtr st.eval.data.next clauses → OldPtr st.eval.data.next environment →
    mark≤st.eval.data.next → AssemblyLisp.AtomicFieldsBelow mark st.eval →
      Lisp.Valid out.eval.data ∧ Lisp.Keeps st.eval.data out.eval.data ∧
        OldPtr out.eval.data.next result ∧ AssemblyLisp.AtomicFieldsBelow mark out.eval :=
  AssemblyLisp.CarFirst.evcon_heap_invariant (projected_primitive_heap_law readerContext printContext) mark (evcon_projects run)

/-- The complete concrete Apply semantics inherits heap validity, old
identity preservation and live results with READ/PRINT laws proved internally.
Physical memory representation, atom range and execution resources stay separate. -/
theorem apply_heap_invariant {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} (mark : Nat) {st out : RuntimeEvalState}
    {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    (run : Apply readerContext printContext st function arguments environment out result events) :
    Lisp.Valid st.eval.data → OldPtr st.eval.data.next function → OldPtr st.eval.data.next arguments → OldPtr st.eval.data.next environment →
    mark≤st.eval.data.next → AssemblyLisp.AtomicFieldsBelow mark st.eval →
      Lisp.Valid out.eval.data ∧ Lisp.Keeps st.eval.data out.eval.data ∧
        OldPtr out.eval.data.next result ∧ AssemblyLisp.AtomicFieldsBelow mark out.eval :=
  AssemblyLisp.CarFirst.apply_heap_invariant (projected_primitive_heap_law readerContext printContext) mark (apply_projects run)

/-- At the application GC entry, current validity, a represented finite
result tree and old atomic child pointers follow from the initial heap and
the two concrete child semantic derivations. No pre-GC valid/result premise
or unproved primitive heap law is introduced. -/
theorem application_pre_gc_invariant {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle current : RuntimeEvalState}
    {address mark : Nat} {function arguments environment values result : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent}
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (sequenced : Evlis readerContext printContext input arguments environment middle values firstEvents)
    (applied : Apply readerContext printContext middle function values environment current result secondEvents)
    (valid : Lisp.Valid input.eval.data) (expressionLive : OldPtr input.eval.data.next (.cell address))
    (environmentLive : OldPtr input.eval.data.next environment) (lower : mark≤input.eval.data.next)
    (below : AssemblyLisp.AtomicFieldsBelow mark input.eval) :
    Lisp.Valid current.eval.data ∧ Lisp.Keeps input.eval.data current.eval.data ∧
      OldPtr current.eval.data.next result ∧ AssemblyLisp.AtomicFieldsBelow mark current.eval ∧
      OldPtr current.eval.data.next environment ∧ AssemblyLisp.AtomicFieldsBelow input.eval.data.next current.eval ∧
      (∃ tree, Represents current.eval.data.heap result tree) :=
  AssemblyLisp.CarFirst.application_pre_gc_invariant (projected_primitive_heap_law readerContext printContext)
    cell (evlis_projects sequenced) (apply_projects applied) valid expressionLive environmentLive lower below

end SectorLisp.AssemblyConcrete

#print axioms SectorLisp.AssemblyConcrete.eval_heap_invariant
#print axioms SectorLisp.AssemblyConcrete.evlis_heap_invariant
#print axioms SectorLisp.AssemblyConcrete.evcon_heap_invariant
#print axioms SectorLisp.AssemblyConcrete.apply_heap_invariant
#print axioms SectorLisp.AssemblyConcrete.application_pre_gc_invariant
