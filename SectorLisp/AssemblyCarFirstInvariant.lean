import SectorLisp.AssemblyCarFirstErasure
import SectorLisp.AssemblyEvalInvariant

namespace SectorLisp.AssemblyLisp.CarFirst

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- The selected allocation profile inherits the checked logical heap law.
Concrete primitive laws remain explicit independent obligations. -/
theorem eval_heap_invariant {effects : PrimitiveEffects} (laws : PrimitiveHeapLaw effects) (mark : Nat)
    {st out : EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (run : Eval effects st expression environment out result events) :
    Lisp.Valid st.data → OldPtr st.data.next expression → OldPtr st.data.next environment →
    mark≤st.data.next → AtomicFieldsBelow mark st →
      Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out :=
  AssemblyLisp.eval_heap_invariant laws mark (eval_erases run)

theorem evlis_heap_invariant {effects : PrimitiveEffects} (laws : PrimitiveHeapLaw effects) (mark : Nat)
    {st out : EvalState} {arguments environment result : Ptr} {events : List X86.BiosEvent}
    (run : Evlis effects st arguments environment out result events) :
    Lisp.Valid st.data → OldPtr st.data.next arguments → OldPtr st.data.next environment →
    mark≤st.data.next → AtomicFieldsBelow mark st →
      Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out :=
  AssemblyLisp.evlis_heap_invariant laws mark (evlis_erases run)

theorem evcon_heap_invariant {effects : PrimitiveEffects} (laws : PrimitiveHeapLaw effects) (mark : Nat)
    {st out : EvalState} {clauses environment result : Ptr} {events : List X86.BiosEvent}
    (run : Evcon effects st clauses environment out result events) :
    Lisp.Valid st.data → OldPtr st.data.next clauses → OldPtr st.data.next environment →
    mark≤st.data.next → AtomicFieldsBelow mark st →
      Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out :=
  AssemblyLisp.evcon_heap_invariant laws mark (evcon_erases run)

theorem apply_heap_invariant {effects : PrimitiveEffects} (laws : PrimitiveHeapLaw effects) (mark : Nat)
    {st out : EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    (run : Apply effects st function arguments environment out result events) :
    Lisp.Valid st.data → OldPtr st.data.next function → OldPtr st.data.next arguments → OldPtr st.data.next environment →
    mark≤st.data.next → AtomicFieldsBelow mark st →
      Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out :=
  AssemblyLisp.apply_heap_invariant laws mark (apply_erases run)

/-- Before the outer application GC, Evlis then Apply derive the current
valid heap, a finite result tree, old environment identity and atomic fields
older than the original saved mark. No intermediate valid/result premise is
added. These are semantic facts; physical symbol/stack bounds stay separate. -/
theorem application_pre_gc_invariant {effects : PrimitiveEffects} (laws : PrimitiveHeapLaw effects)
    {input middle current : EvalState} {address mark : Nat} {function arguments environment values result : Ptr}
    {firstEvents secondEvents : List X86.BiosEvent}
    (cell : fetch input (.cell address)=some (function,arguments))
    (sequenced : Evlis effects input arguments environment middle values firstEvents)
    (applied : Apply effects middle function values environment current result secondEvents)
    (valid : Lisp.Valid input.data) (expressionLive : OldPtr input.data.next (.cell address))
    (environmentLive : OldPtr input.data.next environment) (lower : mark≤input.data.next)
    (below : AtomicFieldsBelow mark input) :
    Lisp.Valid current.data ∧ Lisp.Keeps input.data current.data ∧ OldPtr current.data.next result ∧
      AtomicFieldsBelow mark current ∧ OldPtr current.data.next environment ∧
      AtomicFieldsBelow input.data.next current ∧ (∃ tree, Represents current.data.heap result tree) := by
  have inputValid : HeapStateValid input := by
    refine ⟨valid,?_⟩
    intro symbol car cdr defined
    have fields := below symbol car cdr defined
    exact ⟨oldPtr_mono lower fields.1,oldPtr_mono lower fields.2⟩
  have parts := heap_state_fetch_live inputValid expressionLive cell
  obtain ⟨middleValid,firstKept,valuesLive,middleBelow⟩ :=
    evlis_heap_invariant laws mark sequenced valid parts.2 environmentLive lower below
  obtain ⟨currentValid,secondKept,resultLive,currentBelow⟩ :=
    apply_heap_invariant laws mark applied middleValid (oldPtr_mono firstKept.1 parts.1) valuesLive
      (oldPtr_mono firstKept.1 environmentLive) (Nat.le_trans lower firstKept.1) middleBelow
  have kept := Lisp.keeps_trans firstKept secondKept
  have initialFields : AtomicFieldsBelow input.data.next current := by
    intro symbol car cdr defined
    have fields := currentBelow symbol car cdr defined
    exact ⟨oldPtr_mono lower fields.1,oldPtr_mono lower fields.2⟩
  exact ⟨currentValid,kept,resultLive,currentBelow,oldPtr_mono kept.1 environmentLive,initialFields,
    heapInvariant_represents currentValid resultLive⟩

end SectorLisp.AssemblyLisp.CarFirst

#print axioms SectorLisp.AssemblyLisp.CarFirst.eval_heap_invariant
#print axioms SectorLisp.AssemblyLisp.CarFirst.evlis_heap_invariant
#print axioms SectorLisp.AssemblyLisp.CarFirst.evcon_heap_invariant
#print axioms SectorLisp.AssemblyLisp.CarFirst.apply_heap_invariant
#print axioms SectorLisp.AssemblyLisp.CarFirst.application_pre_gc_invariant
