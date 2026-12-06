import SectorLisp.AtomBounds

namespace SectorLisp.Lisp

macro "atom_bound_branches " limit:ident truth:ident : tactic => `(tactic| (
  next =>
    intro st s env result lookup bounded environment reads
    exact ⟨bounded, assoc_atoms lookup bounded⟩
  next =>
    intro st e args env value rest fields argsFields bounded environment reads
    exact ⟨bounded, (fetch_atoms bounded argsFields).1⟩
  next =>
    intro st st1 e args env value events h' next' root' fields conditional collected conditionalIH
      bounded environment reads
    obtain ⟨bounded1, resultBound⟩ := conditionalIH bounded environment reads
    exact heapCollect_atoms collected bounded1 resultBound
  next =>
    intro st st1 st2 e fn args env values result ev1 ev2 h' next' root' fields notQuote notCond
      arguments applied collected argumentsIH appliedIH bounded environment reads
    have parts := readAtoms_append reads
    obtain ⟨bounded1, valuesBound⟩ := argumentsIH bounded environment parts.1
    obtain ⟨bounded2, resultBound⟩ := appliedIH bounded1 environment parts.2
    exact heapCollect_atoms collected bounded2 resultBound
  next =>
    intro st env bounded environment reads
    exact ⟨bounded, by change 0 ≤ $limit; omega⟩
  next =>
    intro st st1 st2 args e oldTail env value ignored tail values ev1 ev2 fields head tailFields
      remaining headIH remainingIH bounded environment reads
    have parts := readAtoms_append reads
    obtain ⟨bounded1, valueBound⟩ := headIH bounded environment parts.1
    obtain ⟨bounded2, valuesBound⟩ := remainingIH bounded1 environment parts.2
    exact ⟨heapAtoms_write bounded2 valueBound valuesBound, trivial⟩
  next =>
    intro st st1 st2 clauses clause rest test payload env predicate bodyTail body bodyRest ignored
      result ev1 ev2 fields testFields tested positive afterTest bodyFields chosen testedIH chosenIH
      bounded environment reads
    have parts := readAtoms_append reads
    obtain ⟨bounded1, predicateBound⟩ := testedIH bounded environment parts.1
    exact chosenIH bounded1 environment parts.2
  next =>
    intro st st1 st2 clauses clause rest test payload env ignored tail result ev1 ev2 fields
      testFields tested afterTest remaining testedIH remainingIH bounded environment reads
    have parts := readAtoms_append reads
    obtain ⟨bounded1, predicateBound⟩ := testedIH bounded environment parts.1
    exact remainingIH bounded1 environment parts.2
  next =>
    intro st st1 st2 fn args env tag fnTail params bodyTail body rest extended result events fields
      paramsFields bodyFields paired evaluated evaluatedIH bounded environment reads
    obtain ⟨bounded1, extendedBound⟩ := pairlis_atoms paired bounded environment
    exact evaluatedIH bounded1 extendedBound reads
  next =>
    intro st st1 st2 s args env fn result ev1 ev2 above resolved applied resolvedIH appliedIH
      bounded environment reads
    have parts := readAtoms_append reads
    obtain ⟨bounded1, functionBound⟩ := resolvedIH bounded environment parts.1
    exact appliedIH bounded1 environment parts.2
  next =>
    intro st args env p tail q rest fields tailFields bounded environment reads
    refine ⟨bounded, ?_⟩
    unfold eqResult
    split
    · exact $truth
    · change 0 ≤ $limit; omega
  next =>
    intro st args env p tail q rest fields tailFields bounded environment reads
    exact ⟨heapAtoms_write bounded (fetch_atoms bounded fields).1
      (fetch_atoms bounded tailFields).1, trivial⟩
  next =>
    intro st args env p rest fields bounded environment reads
    refine ⟨bounded, ?_⟩
    cases p
    · exact $truth
    · change 0 ≤ $limit; omega
  next =>
    intro st args env p rest x y fields objectFields bounded environment reads
    exact ⟨bounded, (fetch_atoms bounded objectFields).1⟩
  next =>
    intro st args env p rest x y fields objectFields bounded environment reads
    exact ⟨bounded, (fetch_atoms bounded objectFields).2⟩
  next =>
    intro st st1 args env value result readable built bounded environment reads
    exact buildTree_atoms built bounded (reads value (by simp))
  next =>
    intro st args env p rest value fields tree bounded environment reads
    exact ⟨bounded, by change 0 ≤ $limit; omega⟩
  next =>
    intro st env bounded environment reads
    exact ⟨bounded, by change 0 ≤ $limit; omega⟩
))

theorem eval_atoms (cfg : Builtins) (limit : Nat) (truth : cfg.truth ≤ limit)
    {st st' : State} {e env result : Ptr} {events}
    (run : Eval cfg st e env st' result events) :
    HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
      HeapAtoms limit st'.heap ∧ PtrAtoms limit result := by
  refine Eval.rec
    (motive_1 := fun st e env st' result events _ =>
      HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
        HeapAtoms limit st'.heap ∧ PtrAtoms limit result)
    (motive_2 := fun st args env st' result events _ =>
      HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
        HeapAtoms limit st'.heap ∧ PtrAtoms limit result)
    (motive_3 := fun st clauses env st' result events _ =>
      HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
        HeapAtoms limit st'.heap ∧ PtrAtoms limit result)
    (motive_4 := fun st fn args env st' result events _ =>
      HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
        HeapAtoms limit st'.heap ∧ PtrAtoms limit result)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  atom_bound_branches limit truth

theorem evlis_atoms (cfg : Builtins) (limit : Nat) (truth : cfg.truth ≤ limit)
    {st st' : State} {args env result : Ptr} {events}
    (run : Evlis cfg st args env st' result events) :
    HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
      HeapAtoms limit st'.heap ∧ PtrAtoms limit result := by
  refine Evlis.rec
    (motive_1 := fun st e env st' result events _ =>
      HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
        HeapAtoms limit st'.heap ∧ PtrAtoms limit result)
    (motive_2 := fun st args env st' result events _ =>
      HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
        HeapAtoms limit st'.heap ∧ PtrAtoms limit result)
    (motive_3 := fun st clauses env st' result events _ =>
      HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
        HeapAtoms limit st'.heap ∧ PtrAtoms limit result)
    (motive_4 := fun st fn args env st' result events _ =>
      HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
        HeapAtoms limit st'.heap ∧ PtrAtoms limit result)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  atom_bound_branches limit truth

theorem evcon_atoms (cfg : Builtins) (limit : Nat) (truth : cfg.truth ≤ limit)
    {st st' : State} {clauses env result : Ptr} {events}
    (run : Evcon cfg st clauses env st' result events) :
    HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
      HeapAtoms limit st'.heap ∧ PtrAtoms limit result := by
  refine Evcon.rec
    (motive_1 := fun st e env st' result events _ =>
      HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
        HeapAtoms limit st'.heap ∧ PtrAtoms limit result)
    (motive_2 := fun st args env st' result events _ =>
      HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
        HeapAtoms limit st'.heap ∧ PtrAtoms limit result)
    (motive_3 := fun st clauses env st' result events _ =>
      HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
        HeapAtoms limit st'.heap ∧ PtrAtoms limit result)
    (motive_4 := fun st fn args env st' result events _ =>
      HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
        HeapAtoms limit st'.heap ∧ PtrAtoms limit result)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  atom_bound_branches limit truth

theorem apply_atoms (cfg : Builtins) (limit : Nat) (truth : cfg.truth ≤ limit)
    {st st' : State} {fn args env result : Ptr} {events}
    (run : Apply cfg st fn args env st' result events) :
    HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
      HeapAtoms limit st'.heap ∧ PtrAtoms limit result := by
  refine Apply.rec
    (motive_1 := fun st e env st' result events _ =>
      HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
        HeapAtoms limit st'.heap ∧ PtrAtoms limit result)
    (motive_2 := fun st args env st' result events _ =>
      HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
        HeapAtoms limit st'.heap ∧ PtrAtoms limit result)
    (motive_3 := fun st clauses env st' result events _ =>
      HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
        HeapAtoms limit st'.heap ∧ PtrAtoms limit result)
    (motive_4 := fun st fn args env st' result events _ =>
      HeapAtoms limit st.heap → PtrAtoms limit env → ReadAtoms limit events →
        HeapAtoms limit st'.heap ∧ PtrAtoms limit result)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  atom_bound_branches limit truth

end SectorLisp.Lisp

#print axioms SectorLisp.Lisp.eval_atoms
#print axioms SectorLisp.Lisp.evlis_atoms
#print axioms SectorLisp.Lisp.evcon_atoms
#print axioms SectorLisp.Lisp.apply_atoms

