import SectorLisp.AssemblyHeapInvariant

namespace SectorLisp.AssemblyLisp

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Defined atomic fields retain pointers older than an inherited caller mark.
This mark is threaded through nested Eval/Apply calls and their collections. -/
def AtomicFieldsBelow (mark : Nat) (st : EvalState) : Prop :=
  ∀ symbol car cdr, st.atomicFields symbol=some (car,cdr) → OldPtr mark car ∧ OldPtr mark cdr

private theorem heap_valid_of_below {st : EvalState} {mark : Nat}
    (valid : Lisp.Valid st.data) (lower : mark ≤ st.data.next) (fields : AtomicFieldsBelow mark st) :
    HeapStateValid st := by
  refine ⟨valid,?_⟩
  intro symbol car cdr found
  have old := fields symbol car cdr found
  exact ⟨oldPtr_mono lower old.1,oldPtr_mono lower old.2⟩

/-- Pending heap/frame proof obligations for the concrete READ/PRINT effects.
No expected returned Lisp value or machine result is assumed. These laws only
require valid heaps, retained old identities, live result pointers and atomic
field preservation below each inherited caller mark. They must be proved from
actual primitive execution/ABI/domain facts before general conformance uses
the invariant theorem. Defining this interface does not prove either law. -/
structure PrimitiveHeapLaw (effects : PrimitiveEffects) : Prop where
  read : ∀ {st out : EvalState} {arguments first environment result : Ptr} {events : List X86.BiosEvent} {mark : Nat},
    effects.read st arguments first environment out result events →
    Lisp.Valid st.data → OldPtr st.data.next arguments → OldPtr st.data.next first →
    OldPtr st.data.next environment → mark ≤ st.data.next → AtomicFieldsBelow mark st →
    Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out
  print : ∀ {st out : EvalState} {arguments first environment result : Ptr} {events : List X86.BiosEvent} {mark : Nat},
    effects.print st arguments first environment out result events →
    Lisp.Valid st.data → OldPtr st.data.next arguments → OldPtr st.data.next first →
    OldPtr st.data.next environment → mark ≤ st.data.next → AtomicFieldsBelow mark st →
    Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out

/-- Shared branches of the four generated structural assembly recursors. -/
macro "assembly_invariant_branches" laws:ident : tactic => `(tactic| (
  next =>
    intro st environment valid liveExpression liveEnvironment lower below
    exact ⟨valid,Lisp.keeps_refl _,trivial,below⟩
  next =>
    intro st symbol environment result nonNil lookup valid liveExpression liveEnvironment lower below
    exact ⟨valid,Lisp.keeps_refl _,assembly_assoc_live lookup valid liveEnvironment,below⟩
  next =>
    intro st address arguments environment value rest expressionCell argumentCell valid liveExpression liveEnvironment lower below
    have parts := heap_state_fetch_live (heap_valid_of_below valid lower below) liveExpression expressionCell
    have valueLive := (heap_state_fetch_live (heap_valid_of_below valid lower below) parts.2 argumentCell).1
    exact ⟨valid,Lisp.keeps_refl _,valueLive,below⟩
  next =>
    intro st out address clauses environment result events expressionCell conditional conditionalIH valid liveExpression liveEnvironment lower below
    have clausesLive := (heap_state_fetch_live (heap_valid_of_below valid lower below) liveExpression expressionCell).2
    exact conditionalIH valid clausesLive liveEnvironment lower below
  next =>
    intro st st1 st2 address function arguments environment values result firstEvents secondEvents heap next root expressionCell notQuote notCond sequenced applied collected sequencedIH appliedIH valid liveExpression liveEnvironment lower below
    have inputs := heap_state_fetch_live (heap_valid_of_below valid lower below) liveExpression expressionCell
    obtain ⟨valid1,kept1,valuesLive,below1⟩ := sequencedIH valid inputs.2 liveEnvironment lower below
    obtain ⟨valid2,kept2,resultLive,below2⟩ := appliedIH valid1 (oldPtr_mono kept1.1 inputs.1)
      valuesLive (oldPtr_mono kept1.1 liveEnvironment) (Nat.le_trans lower kept1.1) below1
    have kept := Lisp.keeps_trans kept1 kept2
    have oldFields : ∀ symbol car cdr, st2.atomicFields symbol=some (car,cdr) →
        OldPtr st.data.next car ∧ OldPtr st.data.next cdr := by
      intro symbol car cdr found
      have old := below2 symbol car cdr found
      exact ⟨oldPtr_mono lower old.1,oldPtr_mono lower old.2⟩
    obtain ⟨outputValid,outputKept,outputLive,tree⟩ := collect_heap_state_valid
      (heap_valid_of_below valid2 (Nat.le_trans lower kept.1) below2) kept resultLive oldFields collected
    exact ⟨outputValid.1,outputKept,outputLive,below2⟩
  next =>
    intro st environment valid liveArguments liveEnvironment lower below
    exact ⟨valid,Lisp.keeps_refl _,trivial,below⟩
  next =>
    intro st st1 st2 arguments expression savedTail environment value values firstEvents secondEvents nonNil fields evaluated remaining evaluatedIH remainingIH valid liveArguments liveEnvironment lower below
    have inputs := heap_state_fetch_live (heap_valid_of_below valid lower below) liveArguments fields
    obtain ⟨valid1,kept1,valueLive,below1⟩ := evaluatedIH valid inputs.1 liveEnvironment lower below
    obtain ⟨valid2,kept2,valuesLive,below2⟩ := remainingIH valid1 (oldPtr_mono kept1.1 inputs.2)
      (oldPtr_mono kept1.1 liveEnvironment) (Nat.le_trans lower kept1.1) below1
    refine ⟨Lisp.alloc_valid valid2 (oldPtr_mono kept2.1 valueLive) valuesLive,
      Lisp.keeps_trans (Lisp.keeps_trans kept1 kept2) (Lisp.alloc_keeps st2.data value values),?_,below2⟩
    change st2.data.next < st2.data.next+1
    omega
  next =>
    intro st st1 st2 clauses clause rest test payload environment predicate currentClause currentRest ignored bodyTail body bodyRest result firstEvents secondEvents clausesCell testCell tested positive currentCell currentFields bodyFields chosen testedIH chosenIH valid liveClauses liveEnvironment lower below
    have initialClause := (heap_state_fetch_live (heap_valid_of_below valid lower below) liveClauses clausesCell).1
    have testLive := (heap_state_fetch_live (heap_valid_of_below valid lower below) initialClause testCell).1
    obtain ⟨valid1,kept1,predicateLive,below1⟩ := testedIH valid testLive liveEnvironment lower below
    have currentValid := heap_valid_of_below valid1 (Nat.le_trans lower kept1.1) below1
    have currentClauseLive := (heap_state_fetch_live currentValid (oldPtr_mono kept1.1 liveClauses) currentCell).1
    have bodyTailLive := (heap_state_fetch_live currentValid currentClauseLive currentFields).2
    have bodyLive := (heap_state_fetch_live currentValid bodyTailLive bodyFields).1
    obtain ⟨valid2,kept2,resultLive,below2⟩ := chosenIH valid1 bodyLive (oldPtr_mono kept1.1 liveEnvironment)
      (Nat.le_trans lower kept1.1) below1
    exact ⟨valid2,Lisp.keeps_trans kept1 kept2,resultLive,below2⟩
  next =>
    intro st st1 st2 clauses clause rest test payload environment ignored tail result firstEvents secondEvents clausesCell testCell tested currentCell remaining testedIH remainingIH valid liveClauses liveEnvironment lower below
    have initialClause := (heap_state_fetch_live (heap_valid_of_below valid lower below) liveClauses clausesCell).1
    have testLive := (heap_state_fetch_live (heap_valid_of_below valid lower below) initialClause testCell).1
    obtain ⟨valid1,kept1,predicateLive,below1⟩ := testedIH valid testLive liveEnvironment lower below
    have currentValid := heap_valid_of_below valid1 (Nat.le_trans lower kept1.1) below1
    have tailLive := (heap_state_fetch_live currentValid (oldPtr_mono kept1.1 liveClauses) currentCell).2
    obtain ⟨valid2,kept2,resultLive,below2⟩ := remainingIH valid1 tailLive (oldPtr_mono kept1.1 liveEnvironment)
      (Nat.le_trans lower kept1.1) below1
    exact ⟨valid2,Lisp.keeps_trans kept1 kept2,resultLive,below2⟩
  next =>
    intro st data out address arguments environment tag functionTail parameters savedBodyTail ignored bodyTail body rest extended result events functionCell parameterCell paired currentTail currentBody evaluated evaluatedIH valid liveFunction liveArguments liveEnvironment lower below
    have functionTailLive := (heap_state_fetch_live (heap_valid_of_below valid lower below) liveFunction functionCell).2
    have parametersLive := (heap_state_fetch_live (heap_valid_of_below valid lower below) functionTailLive parameterCell).1
    obtain ⟨valid1,kept1,extendedLive⟩ := assembly_pairlis_valid paired valid parametersLive liveArguments liveEnvironment
    have currentValid : HeapStateValid {st with data := data} :=
      heap_valid_of_below valid1 (Nat.le_trans lower kept1.1) below
    have bodyTailLive := (heap_state_fetch_live currentValid (oldPtr_mono kept1.1 functionTailLive) currentTail).2
    have bodyLive := (heap_state_fetch_live currentValid bodyTailLive currentBody).1
    obtain ⟨valid2,kept2,resultLive,below2⟩ := evaluatedIH valid1 bodyLive extendedLive (Nat.le_trans lower kept1.1) below
    exact ⟨valid2,Lisp.keeps_trans kept1 kept2,resultLive,below2⟩
  next =>
    intro st out symbol arguments environment function result events kind lookup applied appliedIH valid liveFunction liveArguments liveEnvironment lower below
    have resolvedLive := assembly_assoc_live lookup valid liveEnvironment
    exact appliedIH valid resolvedLive liveArguments liveEnvironment lower below
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields valid liveFunction liveArguments liveEnvironment lower below
    refine ⟨valid,Lisp.keeps_refl _,?_,below⟩
    unfold eqResult
    split <;> trivial
  next =>
    intro st symbol arguments environment p tail q rest kind fields tailFields valid liveFunction liveArguments liveEnvironment lower below
    have inputs := heap_state_fetch_live (heap_valid_of_below valid lower below) liveArguments fields
    have qLive := (heap_state_fetch_live (heap_valid_of_below valid lower below) inputs.2 tailFields).1
    refine ⟨Lisp.alloc_valid valid inputs.1 qLive,Lisp.alloc_keeps st.data p q,?_,below⟩
    change st.data.next < st.data.next+1
    omega
  next =>
    intro st symbol arguments environment p rest kind fields valid liveFunction liveArguments liveEnvironment lower below
    refine ⟨valid,Lisp.keeps_refl _,?_,below⟩
    cases p <;> trivial
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields valid liveFunction liveArguments liveEnvironment lower below
    have objectLive := (heap_state_fetch_live (heap_valid_of_below valid lower below) liveArguments fields).1
    exact ⟨valid,Lisp.keeps_refl _,(heap_state_fetch_live (heap_valid_of_below valid lower below) objectLive objectFields).1,below⟩
  next =>
    intro st symbol arguments environment p rest x y kind fields objectFields valid liveFunction liveArguments liveEnvironment lower below
    have objectLive := (heap_state_fetch_live (heap_valid_of_below valid lower below) liveArguments fields).1
    exact ⟨valid,Lisp.keeps_refl _,(heap_state_fetch_live (heap_valid_of_below valid lower below) objectLive objectFields).2,below⟩
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive valid liveFunction liveArguments liveEnvironment lower below
    have firstLive := (heap_state_fetch_live (heap_valid_of_below valid lower below) liveArguments fields).1
    exact PrimitiveHeapLaw.read $laws primitive valid liveArguments firstLive liveEnvironment lower below
  next =>
    intro st out symbol arguments environment p rest result events kind fields primitive valid liveFunction liveArguments liveEnvironment lower below
    have firstLive := (heap_state_fetch_live (heap_valid_of_below valid lower below) liveArguments fields).1
    exact PrimitiveHeapLaw.print $laws primitive valid liveArguments firstLive liveEnvironment lower below
))

/-- Conditional logical heap invariant for this structural assembly relation.
The pending primitive laws remain explicit; no machine or BIOS conformance
is asserted by this theorem. -/
theorem eval_heap_invariant {effects : PrimitiveEffects} (laws : PrimitiveHeapLaw effects) (mark : Nat)
    {st out : EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (run : Eval effects st expression environment out result events) :
    Lisp.Valid st.data → OldPtr st.data.next expression → OldPtr st.data.next environment →
    mark ≤ st.data.next → AtomicFieldsBelow mark st →
      Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out := by
  refine Eval.rec
    (motive_1 := fun st expression environment out result _ _ =>
      Lisp.Valid st.data → OldPtr st.data.next expression → OldPtr st.data.next environment →
      mark ≤ st.data.next → AtomicFieldsBelow mark st →
        Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out)
    (motive_2 := fun st expression environment out result _ _ =>
      Lisp.Valid st.data → OldPtr st.data.next expression → OldPtr st.data.next environment →
      mark ≤ st.data.next → AtomicFieldsBelow mark st →
        Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out)
    (motive_3 := fun st expression environment out result _ _ =>
      Lisp.Valid st.data → OldPtr st.data.next expression → OldPtr st.data.next environment →
      mark ≤ st.data.next → AtomicFieldsBelow mark st →
        Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out)
    (motive_4 := fun st function arguments environment out result _ _ =>
      Lisp.Valid st.data → OldPtr st.data.next function → OldPtr st.data.next arguments →
      OldPtr st.data.next environment → mark ≤ st.data.next → AtomicFieldsBelow mark st →
        Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  assembly_invariant_branches laws

/-- Conditional logical heap invariant for this structural assembly relation.
The pending primitive laws remain explicit; no machine or BIOS conformance
is asserted by this theorem. -/
theorem evlis_heap_invariant {effects : PrimitiveEffects} (laws : PrimitiveHeapLaw effects) (mark : Nat)
    {st out : EvalState} {arguments environment result : Ptr} {events : List X86.BiosEvent}
    (run : Evlis effects st arguments environment out result events) :
    Lisp.Valid st.data → OldPtr st.data.next arguments → OldPtr st.data.next environment →
    mark ≤ st.data.next → AtomicFieldsBelow mark st →
      Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out := by
  refine Evlis.rec
    (motive_1 := fun st expression environment out result _ _ =>
      Lisp.Valid st.data → OldPtr st.data.next expression → OldPtr st.data.next environment →
      mark ≤ st.data.next → AtomicFieldsBelow mark st →
        Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out)
    (motive_2 := fun st expression environment out result _ _ =>
      Lisp.Valid st.data → OldPtr st.data.next expression → OldPtr st.data.next environment →
      mark ≤ st.data.next → AtomicFieldsBelow mark st →
        Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out)
    (motive_3 := fun st expression environment out result _ _ =>
      Lisp.Valid st.data → OldPtr st.data.next expression → OldPtr st.data.next environment →
      mark ≤ st.data.next → AtomicFieldsBelow mark st →
        Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out)
    (motive_4 := fun st function arguments environment out result _ _ =>
      Lisp.Valid st.data → OldPtr st.data.next function → OldPtr st.data.next arguments →
      OldPtr st.data.next environment → mark ≤ st.data.next → AtomicFieldsBelow mark st →
        Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  assembly_invariant_branches laws

/-- Conditional logical heap invariant for this structural assembly relation.
The pending primitive laws remain explicit; no machine or BIOS conformance
is asserted by this theorem. -/
theorem evcon_heap_invariant {effects : PrimitiveEffects} (laws : PrimitiveHeapLaw effects) (mark : Nat)
    {st out : EvalState} {clauses environment result : Ptr} {events : List X86.BiosEvent}
    (run : Evcon effects st clauses environment out result events) :
    Lisp.Valid st.data → OldPtr st.data.next clauses → OldPtr st.data.next environment →
    mark ≤ st.data.next → AtomicFieldsBelow mark st →
      Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out := by
  refine Evcon.rec
    (motive_1 := fun st expression environment out result _ _ =>
      Lisp.Valid st.data → OldPtr st.data.next expression → OldPtr st.data.next environment →
      mark ≤ st.data.next → AtomicFieldsBelow mark st →
        Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out)
    (motive_2 := fun st expression environment out result _ _ =>
      Lisp.Valid st.data → OldPtr st.data.next expression → OldPtr st.data.next environment →
      mark ≤ st.data.next → AtomicFieldsBelow mark st →
        Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out)
    (motive_3 := fun st expression environment out result _ _ =>
      Lisp.Valid st.data → OldPtr st.data.next expression → OldPtr st.data.next environment →
      mark ≤ st.data.next → AtomicFieldsBelow mark st →
        Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out)
    (motive_4 := fun st function arguments environment out result _ _ =>
      Lisp.Valid st.data → OldPtr st.data.next function → OldPtr st.data.next arguments →
      OldPtr st.data.next environment → mark ≤ st.data.next → AtomicFieldsBelow mark st →
        Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  assembly_invariant_branches laws

/-- Conditional logical heap invariant for this structural assembly relation.
The pending primitive laws remain explicit; no machine or BIOS conformance
is asserted by this theorem. -/
theorem apply_heap_invariant {effects : PrimitiveEffects} (laws : PrimitiveHeapLaw effects) (mark : Nat)
    {st out : EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    (run : Apply effects st function arguments environment out result events) :
    Lisp.Valid st.data → OldPtr st.data.next function → OldPtr st.data.next arguments →
    OldPtr st.data.next environment →
    mark ≤ st.data.next → AtomicFieldsBelow mark st →
      Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out := by
  refine Apply.rec
    (motive_1 := fun st expression environment out result _ _ =>
      Lisp.Valid st.data → OldPtr st.data.next expression → OldPtr st.data.next environment →
      mark ≤ st.data.next → AtomicFieldsBelow mark st →
        Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out)
    (motive_2 := fun st expression environment out result _ _ =>
      Lisp.Valid st.data → OldPtr st.data.next expression → OldPtr st.data.next environment →
      mark ≤ st.data.next → AtomicFieldsBelow mark st →
        Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out)
    (motive_3 := fun st expression environment out result _ _ =>
      Lisp.Valid st.data → OldPtr st.data.next expression → OldPtr st.data.next environment →
      mark ≤ st.data.next → AtomicFieldsBelow mark st →
        Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out)
    (motive_4 := fun st function arguments environment out result _ _ =>
      Lisp.Valid st.data → OldPtr st.data.next function → OldPtr st.data.next arguments →
      OldPtr st.data.next environment → mark ≤ st.data.next → AtomicFieldsBelow mark st →
        Lisp.Valid out.data ∧ Lisp.Keeps st.data out.data ∧ OldPtr out.data.next result ∧ AtomicFieldsBelow mark out)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  assembly_invariant_branches laws

/-- The logical heap invariant supplies the finite represented value needed
by the actual GC resource theorem; its depth/cell bounds are still separate. -/
theorem eval_heap_result_represents {effects : PrimitiveEffects} (laws : PrimitiveHeapLaw effects) (mark : Nat)
    {st out : EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    (run : Eval effects st expression environment out result events)
    (valid : Lisp.Valid st.data) (expressionLive : OldPtr st.data.next expression)
    (environmentLive : OldPtr st.data.next environment) (lower : mark ≤ st.data.next)
    (below : AtomicFieldsBelow mark st) : ∃ value, Represents out.data.heap result value := by
  obtain ⟨outputValid,kept,resultLive,outputBelow⟩ :=
    eval_heap_invariant laws mark run valid expressionLive environmentLive lower below
  exact heapInvariant_represents outputValid resultLive

/-- The original caller's old heap roots retain their encoded identity and
represented tree through logical evaluation, including application GC. This
is not a physical byte/register or BIOS-world frame theorem. -/
theorem eval_heap_preserves_old_tree {effects : PrimitiveEffects} (laws : PrimitiveHeapLaw effects) (mark : Nat)
    {st out : EvalState} {expression environment result pointer : Ptr} {events : List X86.BiosEvent} {value : Value}
    (run : Eval effects st expression environment out result events)
    (valid : Lisp.Valid st.data) (expressionLive : OldPtr st.data.next expression)
    (environmentLive : OldPtr st.data.next environment) (lower : mark ≤ st.data.next)
    (below : AtomicFieldsBelow mark st) (old : OldPtr st.data.next pointer)
    (tree : Represents st.data.heap pointer value) : Represents out.data.heap pointer value := by
  obtain ⟨outputValid,kept,resultLive,outputBelow⟩ :=
    eval_heap_invariant laws mark run valid expressionLive environmentLive lower below
  exact Lisp.keeps_tree valid kept old tree

end SectorLisp.AssemblyLisp

#print axioms SectorLisp.AssemblyLisp.eval_heap_invariant
#print axioms SectorLisp.AssemblyLisp.evlis_heap_invariant
#print axioms SectorLisp.AssemblyLisp.evcon_heap_invariant
#print axioms SectorLisp.AssemblyLisp.apply_heap_invariant
#print axioms SectorLisp.AssemblyLisp.eval_heap_result_represents
#print axioms SectorLisp.AssemblyLisp.eval_heap_preserves_old_tree
