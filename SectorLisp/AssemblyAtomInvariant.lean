import SectorLisp.AssemblyEvalInvariant
import SectorLisp.X86.AssemblyHeapRep
import SectorLisp.AtomBounds

namespace SectorLisp.AssemblyLisp

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Defined atomic fields and heap fields retain the 15-bit atom-code range.
This is independent of cell liveness and symbol-name table membership. -/
def AtomicFieldAtoms (st : EvalState) : Prop :=
  ∀ symbol car cdr, st.atomicFields symbol=some (car,cdr) → PtrAtoms 32767 car ∧ PtrAtoms 32767 cdr

def HeapAtomState (st : EvalState) : Prop := HeapAtoms 32767 st.data.heap ∧ AtomicFieldAtoms st

/-- Pending atom-range obligations for concrete primitive effects. They do
not specify an expected returned Lisp value, restrict PRINT to NIL, or prove
an IO implementation. Actual READ/PRINT byte/ABI/domain proofs must discharge
these obligations before full machine refinement uses the invariant. -/
structure PrimitiveAtomLaw (effects : PrimitiveEffects) : Prop where
  read : ∀ {st out : EvalState} {arguments first environment result : Ptr} {events : List X86.BiosEvent},
    effects.read st arguments first environment out result events →
    HeapAtomState st → PtrAtoms 32767 arguments → PtrAtoms 32767 first → PtrAtoms 32767 environment →
    HeapAtomState out ∧ PtrAtoms 32767 result
  print : ∀ {st out : EvalState} {arguments first environment result : Ptr} {events : List X86.BiosEvent},
    effects.print st arguments first environment out result events →
    HeapAtomState st → PtrAtoms 32767 arguments → PtrAtoms 32767 first → PtrAtoms 32767 environment →
    HeapAtomState out ∧ PtrAtoms 32767 result

theorem assembly_assoc_atoms {heap : Heap} {key environment result : Ptr}
    (run : Assoc heap key environment result) (bounded : HeapAtoms 32767 heap) : PtrAtoms 32767 result := by
  induction run with
  | hit environmentCell bindingCell => exact (Lisp.fetch_atoms bounded bindingCell).2
  | miss environmentCell bindingCell different tail ih => exact ih

theorem assembly_pairlis_atoms {st out : State} {parameters arguments environment result : Ptr}
    (run : Pairlis st parameters arguments environment out result) :
    HeapAtoms 32767 st.heap → PtrAtoms 32767 environment → HeapAtoms 32767 out.heap ∧ PtrAtoms 32767 result := by
  induction run with
  | nil st arguments environment =>
    intro bounded environmentAtoms
    exact ⟨bounded,environmentAtoms⟩
  | @binding st out parameters arguments environment p ps q qs result parameterCell argumentCell tail ih =>
    intro bounded environmentAtoms
    have pAtoms := (Lisp.fetch_atoms bounded parameterCell).1
    have qAtoms := (Lisp.fetch_atoms bounded argumentCell).1
    have nextHeap : HeapAtoms 32767
        (Lisp.alloc (Lisp.alloc st p q) (.cell st.next) environment).heap :=
      heapAtoms_write (heapAtoms_write bounded pAtoms qAtoms) (by trivial) environmentAtoms
    exact ih nextHeap (by trivial)

theorem heap_state_fetch_atoms {st : EvalState} {pointer car cdr : Ptr}
    (bounded : HeapAtomState st) (fields : fetch st pointer=some (car,cdr)) :
    PtrAtoms 32767 car ∧ PtrAtoms 32767 cdr := by
  cases pointer with
  | atom symbol => exact bounded.2 symbol car cdr fields
  | cell address => exact bounded.1 address car cdr fields

macro "assembly_atom_branches" laws:ident : tactic => `(tactic| (
  next =>
    intro st environment bounded expressionAtoms environmentAtoms
    exact ⟨bounded,by change (0 : Nat) ≤ 32767; decide⟩
  next =>
    intro st symbol environment result nonNil lookup bounded expressionAtoms environmentAtoms
    exact ⟨bounded,assembly_assoc_atoms lookup bounded.1⟩
  next =>
    intro st address arguments environment value rest expressionCell argumentCell bounded expressionAtoms environmentAtoms
    have argumentAtoms := (heap_state_fetch_atoms bounded expressionCell).2
    exact ⟨bounded,(heap_state_fetch_atoms bounded argumentCell).1⟩
  next =>
    intro st out address clauses environment result events expressionCell conditional conditionalIH bounded expressionAtoms environmentAtoms
    have clausesAtoms := (heap_state_fetch_atoms bounded expressionCell).2
    exact conditionalIH bounded clausesAtoms environmentAtoms
  next =>
    intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root expressionCell notQuote notCond sequenced applied collected sequencedIH appliedIH bounded expressionAtoms environmentAtoms
    have inputs := heap_state_fetch_atoms bounded expressionCell
    obtain ⟨bounded1,valuesAtoms⟩ := sequencedIH bounded inputs.2 environmentAtoms
    obtain ⟨bounded2,resultAtoms⟩ := appliedIH bounded1 inputs.1 valuesAtoms environmentAtoms
    obtain ⟨heapAtoms,rootAtoms⟩ := heapCollect_atoms collected bounded2.1 resultAtoms
    exact ⟨⟨heapAtoms,bounded2.2⟩,rootAtoms⟩
  next =>
    intro st environment bounded argumentsAtoms environmentAtoms
    exact ⟨bounded,by change (0 : Nat) ≤ 32767; decide⟩
  next =>
    intro st st1 st2 arguments expression savedTail environment value values firstEvents secondEvents nonNil fields evaluated remaining evaluatedIH remainingIH bounded argumentsAtoms environmentAtoms
    have inputs := heap_state_fetch_atoms bounded fields
    obtain ⟨bounded1,valueAtoms⟩ := evaluatedIH bounded inputs.1 environmentAtoms
    obtain ⟨bounded2,valuesAtoms⟩ := remainingIH bounded1 inputs.2 environmentAtoms
    exact ⟨⟨heapAtoms_write bounded2.1 valueAtoms valuesAtoms,bounded2.2⟩,by trivial⟩
  next =>
    intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored bodyTail body bodyRest result firstEvents secondEvents clausesCell testCell tested positive currentCell currentFields bodyFields chosen testedIH chosenIH bounded clausesAtoms environmentAtoms
    have initialClause := (heap_state_fetch_atoms bounded clausesCell).1
    have testAtoms := (heap_state_fetch_atoms bounded testCell).1
    obtain ⟨bounded1,predicateAtoms⟩ := testedIH bounded testAtoms environmentAtoms
    have currentClauseAtoms := (heap_state_fetch_atoms bounded1 currentCell).1
    have bodyTailAtoms := (heap_state_fetch_atoms bounded1 currentFields).2
    have bodyAtoms := (heap_state_fetch_atoms bounded1 bodyFields).1
    exact chosenIH bounded1 bodyAtoms environmentAtoms
  next =>
    intro st st1 st2 clauses clause rest test payload environment ignored tail result firstEvents secondEvents clausesCell testCell tested currentCell remaining testedIH remainingIH bounded clausesAtoms environmentAtoms
    have initialClause := (heap_state_fetch_atoms bounded clausesCell).1
    have testAtoms := (heap_state_fetch_atoms bounded testCell).1
    obtain ⟨bounded1,predicateAtoms⟩ := testedIH bounded testAtoms environmentAtoms
    have tailAtoms := (heap_state_fetch_atoms bounded1 currentCell).2
    exact remainingIH bounded1 tailAtoms environmentAtoms
  next =>
    intro st data out address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest extended result events functionCell parameterCell paired currentTail currentBody evaluated evaluatedIH bounded functionAtoms argumentsAtoms environmentAtoms
    have parameterAtoms := (heap_state_fetch_atoms bounded parameterCell).1
    obtain ⟨dataAtoms,extendedAtoms⟩ := assembly_pairlis_atoms paired bounded.1 environmentAtoms
    have bounded1 : HeapAtomState {st with data := data} := ⟨dataAtoms,bounded.2⟩
    have bodyAtoms := (heap_state_fetch_atoms bounded1 currentBody).1
    exact evaluatedIH bounded1 bodyAtoms extendedAtoms
  next =>
    intro st out symbol arguments environment function result events kind lookup applied appliedIH bounded functionAtoms argumentsAtoms environmentAtoms
    have resolvedAtoms := assembly_assoc_atoms lookup bounded.1
    exact appliedIH bounded resolvedAtoms argumentsAtoms environmentAtoms
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields bounded functionAtoms argumentsAtoms environmentAtoms
    refine ⟨bounded,?_⟩
    unfold eqResult
    split <;> simp [PtrAtoms,truth]
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields bounded functionAtoms argumentsAtoms environmentAtoms
    have pAtoms := (heap_state_fetch_atoms bounded fields).1
    have qAtoms := (heap_state_fetch_atoms bounded tailFields).1
    exact ⟨⟨heapAtoms_write bounded.1 pAtoms qAtoms,bounded.2⟩,by trivial⟩
  next =>
    intro st symbol arguments environment p rest kind fields bounded functionAtoms argumentsAtoms environmentAtoms
    refine ⟨bounded,?_⟩
    cases p <;> simp [PtrAtoms,atomResult,truth]
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields bounded functionAtoms argumentsAtoms environmentAtoms
    exact ⟨bounded,(heap_state_fetch_atoms bounded objectFields).1⟩
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields bounded functionAtoms argumentsAtoms environmentAtoms
    exact ⟨bounded,(heap_state_fetch_atoms bounded objectFields).2⟩
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive bounded functionAtoms argumentsAtoms environmentAtoms
    have firstAtoms := (heap_state_fetch_atoms bounded fields).1
    exact PrimitiveAtomLaw.read $laws primitive bounded argumentsAtoms firstAtoms environmentAtoms
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive bounded functionAtoms argumentsAtoms environmentAtoms
    have firstAtoms := (heap_state_fetch_atoms bounded fields).1
    exact PrimitiveAtomLaw.print $laws primitive bounded argumentsAtoms firstAtoms environmentAtoms
))

/-- Conditional structural atom-range invariant; primitive atom laws remain
explicit proof obligations, with machine/symbol/world refinement separate. -/
theorem eval_atom_invariant {effects : PrimitiveEffects} (laws : PrimitiveAtomLaw effects)
    {st out : EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (run : Eval effects st expression environment out result events) :
    HeapAtomState st → PtrAtoms 32767 expression → PtrAtoms 32767 environment → HeapAtomState out ∧ PtrAtoms 32767 result := by
  refine Eval.rec
    (motive_1 := fun st expression environment out result _ _ =>
      HeapAtomState st → PtrAtoms 32767 expression → PtrAtoms 32767 environment →
        HeapAtomState out ∧ PtrAtoms 32767 result)
    (motive_2 := fun st expression environment out result _ _ =>
      HeapAtomState st → PtrAtoms 32767 expression → PtrAtoms 32767 environment →
        HeapAtomState out ∧ PtrAtoms 32767 result)
    (motive_3 := fun st expression environment out result _ _ =>
      HeapAtomState st → PtrAtoms 32767 expression → PtrAtoms 32767 environment →
        HeapAtomState out ∧ PtrAtoms 32767 result)
    (motive_4 := fun st function arguments environment out result _ _ =>
      HeapAtomState st → PtrAtoms 32767 function → PtrAtoms 32767 arguments → PtrAtoms 32767 environment →
        HeapAtomState out ∧ PtrAtoms 32767 result)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  assembly_atom_branches laws

/-- Conditional structural atom-range invariant; primitive atom laws remain
explicit proof obligations, with machine/symbol/world refinement separate. -/
theorem evlis_atom_invariant {effects : PrimitiveEffects} (laws : PrimitiveAtomLaw effects)
    {st out : EvalState} {arguments environment result : Ptr} {events : List X86.BiosEvent}
    (run : Evlis effects st arguments environment out result events) :
    HeapAtomState st → PtrAtoms 32767 arguments → PtrAtoms 32767 environment → HeapAtomState out ∧ PtrAtoms 32767 result := by
  refine Evlis.rec
    (motive_1 := fun st expression environment out result _ _ =>
      HeapAtomState st → PtrAtoms 32767 expression → PtrAtoms 32767 environment →
        HeapAtomState out ∧ PtrAtoms 32767 result)
    (motive_2 := fun st expression environment out result _ _ =>
      HeapAtomState st → PtrAtoms 32767 expression → PtrAtoms 32767 environment →
        HeapAtomState out ∧ PtrAtoms 32767 result)
    (motive_3 := fun st expression environment out result _ _ =>
      HeapAtomState st → PtrAtoms 32767 expression → PtrAtoms 32767 environment →
        HeapAtomState out ∧ PtrAtoms 32767 result)
    (motive_4 := fun st function arguments environment out result _ _ =>
      HeapAtomState st → PtrAtoms 32767 function → PtrAtoms 32767 arguments → PtrAtoms 32767 environment →
        HeapAtomState out ∧ PtrAtoms 32767 result)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  assembly_atom_branches laws

/-- Conditional structural atom-range invariant; primitive atom laws remain
explicit proof obligations, with machine/symbol/world refinement separate. -/
theorem evcon_atom_invariant {effects : PrimitiveEffects} (laws : PrimitiveAtomLaw effects)
    {st out : EvalState} {clauses environment result : Ptr} {events : List X86.BiosEvent}
    (run : Evcon effects st clauses environment out result events) :
    HeapAtomState st → PtrAtoms 32767 clauses → PtrAtoms 32767 environment → HeapAtomState out ∧ PtrAtoms 32767 result := by
  refine Evcon.rec
    (motive_1 := fun st expression environment out result _ _ =>
      HeapAtomState st → PtrAtoms 32767 expression → PtrAtoms 32767 environment →
        HeapAtomState out ∧ PtrAtoms 32767 result)
    (motive_2 := fun st expression environment out result _ _ =>
      HeapAtomState st → PtrAtoms 32767 expression → PtrAtoms 32767 environment →
        HeapAtomState out ∧ PtrAtoms 32767 result)
    (motive_3 := fun st expression environment out result _ _ =>
      HeapAtomState st → PtrAtoms 32767 expression → PtrAtoms 32767 environment →
        HeapAtomState out ∧ PtrAtoms 32767 result)
    (motive_4 := fun st function arguments environment out result _ _ =>
      HeapAtomState st → PtrAtoms 32767 function → PtrAtoms 32767 arguments → PtrAtoms 32767 environment →
        HeapAtomState out ∧ PtrAtoms 32767 result)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  assembly_atom_branches laws

/-- Conditional structural atom-range invariant; primitive atom laws remain
explicit proof obligations, with machine/symbol/world refinement separate. -/
theorem apply_atom_invariant {effects : PrimitiveEffects} (laws : PrimitiveAtomLaw effects)
    {st out : EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    (run : Apply effects st function arguments environment out result events) :
    HeapAtomState st → PtrAtoms 32767 function → PtrAtoms 32767 arguments → PtrAtoms 32767 environment → HeapAtomState out ∧ PtrAtoms 32767 result := by
  refine Apply.rec
    (motive_1 := fun st expression environment out result _ _ =>
      HeapAtomState st → PtrAtoms 32767 expression → PtrAtoms 32767 environment →
        HeapAtomState out ∧ PtrAtoms 32767 result)
    (motive_2 := fun st expression environment out result _ _ =>
      HeapAtomState st → PtrAtoms 32767 expression → PtrAtoms 32767 environment →
        HeapAtomState out ∧ PtrAtoms 32767 result)
    (motive_3 := fun st expression environment out result _ _ =>
      HeapAtomState st → PtrAtoms 32767 expression → PtrAtoms 32767 environment →
        HeapAtomState out ∧ PtrAtoms 32767 result)
    (motive_4 := fun st function arguments environment out result _ _ =>
      HeapAtomState st → PtrAtoms 32767 function → PtrAtoms 32767 arguments → PtrAtoms 32767 environment →
        HeapAtomState out ∧ PtrAtoms 32767 result)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  assembly_atom_branches laws

/-- Input memory representation derives heap/atomic atom-code bounds, without
assuming symbol name-table membership or external BIOS-world evolution. -/
theorem eval_memory_atom_state {semantic : EvalState} {machine : X86.State}
    (rep : X86.EvalMemoryRep semantic machine) : HeapAtomState semantic := by
  refine ⟨X86.machine_heap_atom_bounds rep.heap,?_⟩
  intro symbol car cdr found
  have words := rep.atomic symbol car cdr found
  exact ⟨X86.ptr_in_heap_atoms words.2.1.1,X86.ptr_in_heap_atoms words.2.1.2⟩

/-- Logical heap liveness plus atom-code bounds imply the common machine
pointer bound for every structural Eval result. Actual output encoding,
frontier capacity, CPU traces and BIOS observations remain to be proved. -/
theorem eval_heap_atom_pointer_bound {effects : PrimitiveEffects}
    (heapLaw : PrimitiveHeapLaw effects) (atomLaw : PrimitiveAtomLaw effects) (mark : Nat)
    {st out : EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (run : Eval effects st expression environment out result events)
    (valid : Lisp.Valid st.data) (expressionLive : OldPtr st.data.next expression)
    (environmentLive : OldPtr st.data.next environment) (lower : mark ≤ st.data.next)
    (below : AtomicFieldsBelow mark st) (bounded : HeapAtomState st)
    (expressionAtoms : PtrAtoms 32767 expression) (environmentAtoms : PtrAtoms 32767 environment) :
    Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ X86.PtrInHeap out.data.next result ∧
      HeapAtomState out ∧ AtomicFieldsBelow mark out := by
  obtain ⟨validOut,kept,resultLive,belowOut⟩ :=
    eval_heap_invariant heapLaw mark run valid expressionLive environmentLive lower below
  obtain ⟨atomsOut,resultAtoms⟩ := eval_atom_invariant atomLaw run bounded expressionAtoms environmentAtoms
  exact ⟨validOut,kept,X86.ptr_in_heap_of_old_atoms resultLive resultAtoms,atomsOut,belowOut⟩

end SectorLisp.AssemblyLisp

#print axioms SectorLisp.AssemblyLisp.assembly_assoc_atoms
#print axioms SectorLisp.AssemblyLisp.assembly_pairlis_atoms
#print axioms SectorLisp.AssemblyLisp.heap_state_fetch_atoms
#print axioms SectorLisp.AssemblyLisp.eval_atom_invariant
#print axioms SectorLisp.AssemblyLisp.evlis_atom_invariant
#print axioms SectorLisp.AssemblyLisp.evcon_atom_invariant
#print axioms SectorLisp.AssemblyLisp.apply_atom_invariant
#print axioms SectorLisp.AssemblyLisp.eval_memory_atom_state
#print axioms SectorLisp.AssemblyLisp.eval_heap_atom_pointer_bound
