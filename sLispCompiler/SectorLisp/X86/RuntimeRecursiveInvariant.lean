import SectorLisp.X86.RuntimeCallEntry
import SectorLisp.X86.AssemblyHeapRep
import SectorLisp.AssemblyConcreteHeapInvariant
import SectorLisp.AssemblyConcreteNames
import SectorLisp.AssemblyConcreteAtomicFrame

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Semantic facts threaded through the actual mutual machine proof. Heap
validity is distinct from machine memory representation. Atomic fields remain
before the monotone symbol frontier; their pointer liveness is derived from
actual representation at each machine entry, not separately postulated. -/
structure RuntimeRecursiveInvariant (semantic : RuntimeEvalState) : Prop where
  valid : Lisp.Valid semantic.eval.data
  codeLower : 471≤semantic.finish
  fieldsBefore : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) → symbol+3<semantic.finish

/-- Actual represented atomic child pointers are live below the current
frontier. Logical OldPtr alone is not used to infer bounded machine pointers;
the implication here runs from the existing stronger machine representation. -/
theorem runtime_rep_atomic_below {semantic : RuntimeEvalState} {machine : State}
    (rep : RuntimeEvalRep semantic machine) :
    AssemblyLisp.AtomicFieldsBelow semantic.eval.data.next semantic.eval := by
  intro symbol car cdr found
  have children := (rep.evaluation.atomic symbol car cdr found).2.1
  exact ⟨ptr_in_heap_old children.1,ptr_in_heap_old children.2⟩

/-- The namespace invariant supplies the existing application GC byte bound
without assuming an invariant of the eventual pre-GC machine state. -/
theorem runtime_recursive_field_bytes {semantic : RuntimeEvalState}
    (invariant : RuntimeRecursiveInvariant semantic) :
    ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) → symbol+3<semantic.finish+1 := by
  intro symbol car cdr found
  have below := invariant.fieldsBefore symbol car cdr found
  omega

/-- Proved heap validity plus the complete semantic name/atomic frames
transport the recursive invariant. No output machine representation or trace
is assumed by this semantic composition theorem. -/
theorem runtime_recursive_invariant_transport {input output : RuntimeEvalState}
    (invariant : RuntimeRecursiveInvariant input) (valid : Lisp.Valid output.eval.data)
    (names : input.finish≤output.finish)
    (fields : output.eval.atomicFields=input.eval.atomicFields) :
    RuntimeRecursiveInvariant output := by
  refine ⟨valid,Nat.le_trans invariant.codeLower names,?_⟩
  intro symbol car cdr found
  rw [fields] at found
  exact Nat.lt_of_lt_of_le (invariant.fieldsBefore symbol car cdr found) names

/-- Full finite Eval semantics and actual uniform input derive the semantic
invariant needed by its next sibling call. Primitive heap laws are proved
inside the concrete heap theorem; no successful child machine is a premise. -/
theorem runtime_eval_recursive_invariant {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input output : RuntimeEvalState}
    {before : State} {limit reserve : Nat} {expression environment result : Ptr} {events : List BiosEvent}
    (parent : RuntimeEvalEntry input before limit reserve expression environment)
    (invariant : RuntimeRecursiveInvariant input)
    (run : AssemblyConcrete.Eval readerContext printContext input expression environment output result events) :
    RuntimeRecursiveInvariant output := by
  have heap := AssemblyConcrete.eval_heap_invariant input.eval.data.next run invariant.valid
    (ptr_in_heap_old parent.expressionBound) (ptr_in_heap_old parent.environmentBound) (Nat.le_refl _)
    (runtime_rep_atomic_below parent.representation.runtime)
  exact runtime_recursive_invariant_transport invariant heap.1 (eval_name_frame run).1 (eval_atomic_fields run)

/-- Full Evlis semantics retains recursive heap/namespace facts across all
head and tail effects, including READ/PRINT and nested collection. -/
theorem runtime_evlis_recursive_invariant {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input output : RuntimeEvalState}
    {before : State} {limit reserve : Nat} {arguments environment result : Ptr} {events : List BiosEvent}
    (parent : RuntimeEvlisEntry input before limit reserve arguments environment)
    (invariant : RuntimeRecursiveInvariant input)
    (run : AssemblyConcrete.Evlis readerContext printContext input arguments environment output result events) :
    RuntimeRecursiveInvariant output := by
  have heap := AssemblyConcrete.evlis_heap_invariant input.eval.data.next run invariant.valid
    (ptr_in_heap_old parent.argumentsBound) (ptr_in_heap_old parent.environmentBound) (Nat.le_refl _)
    (runtime_rep_atomic_below parent.representation.runtime)
  exact runtime_recursive_invariant_transport invariant heap.1 (evlis_name_frame run).1 (evlis_atomic_fields run)

/-- Full Evcon semantics derives valid current heaps and monotone namespace
separation before either selected-body Eval or recursive remainder Evcon. -/
theorem runtime_evcon_recursive_invariant {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input output : RuntimeEvalState}
    {before : State} {limit reserve : Nat} {clauses environment result : Ptr} {events : List BiosEvent}
    (parent : RuntimeEvconEntry input before limit reserve clauses environment)
    (invariant : RuntimeRecursiveInvariant input)
    (run : AssemblyConcrete.Evcon readerContext printContext input clauses environment output result events) :
    RuntimeRecursiveInvariant output := by
  have heap := AssemblyConcrete.evcon_heap_invariant input.eval.data.next run invariant.valid
    (ptr_in_heap_old parent.clausesBound) (ptr_in_heap_old parent.environmentBound) (Nat.le_refl _)
    (runtime_rep_atomic_below parent.representation.runtime)
  exact runtime_recursive_invariant_transport invariant heap.1 (evcon_name_frame run).1 (evcon_atomic_fields run)

/-- Full Apply semantics derives the recursive invariant of its result state.
This is semantic preservation; the actual Apply BIOS theorem remains separate. -/
theorem runtime_apply_recursive_invariant {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input output : RuntimeEvalState}
    {before : State} {limit reserve : Nat} {function arguments environment result : Ptr} {events : List BiosEvent}
    (parent : RuntimeApplyEntry input before limit reserve function arguments environment)
    (invariant : RuntimeRecursiveInvariant input)
    (run : AssemblyConcrete.Apply readerContext printContext input function arguments environment output result events) :
    RuntimeRecursiveInvariant output := by
  have heap := AssemblyConcrete.apply_heap_invariant input.eval.data.next run invariant.valid
    (ptr_in_heap_old parent.functionBound) (ptr_in_heap_old parent.argumentsBound) (ptr_in_heap_old parent.environmentBound)
    (Nat.le_refl _) (runtime_rep_atomic_below parent.representation.runtime)
  exact runtime_recursive_invariant_transport invariant heap.1 (apply_name_frame run).1 (apply_atomic_fields run)

/-- Anonymous Pairlis derives the body state's valid heap from original
validity and live input pointers. Names/frontier/atomic map stay unchanged;
no post-Pairlis heap validity or machine output is an input premise. -/
theorem runtime_pairlis_recursive_invariant {input : RuntimeEvalState} {data : Lisp.State}
    {before : State} {limit reserve : Nat} {function parameters arguments environment extended : Ptr}
    (parent : RuntimeApplyEntry input before limit reserve function arguments environment)
    (invariant : RuntimeRecursiveInvariant input)
    (parametersBound : PtrInHeap input.eval.data.next parameters)
    (run : AssemblyLisp.Pairlis input.eval.data parameters arguments environment data extended) :
    RuntimeRecursiveInvariant (runtimePairlis input data) ∧ Lisp.Keeps input.eval.data data ∧ OldPtr data.next extended := by
  obtain ⟨valid,kept,live⟩ := AssemblyLisp.assembly_pairlis_valid run invariant.valid
    (ptr_in_heap_old parametersBound) (ptr_in_heap_old parent.argumentsBound) (ptr_in_heap_old parent.environmentBound)
  exact ⟨runtime_recursive_invariant_transport invariant valid (Nat.le_refl _) rfl,kept,live⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_rep_atomic_below
#print axioms SectorLisp.X86.runtime_recursive_field_bytes
#print axioms SectorLisp.X86.runtime_recursive_invariant_transport
#print axioms SectorLisp.X86.runtime_eval_recursive_invariant
#print axioms SectorLisp.X86.runtime_evlis_recursive_invariant
#print axioms SectorLisp.X86.runtime_evcon_recursive_invariant
#print axioms SectorLisp.X86.runtime_apply_recursive_invariant
#print axioms SectorLisp.X86.runtime_pairlis_recursive_invariant
