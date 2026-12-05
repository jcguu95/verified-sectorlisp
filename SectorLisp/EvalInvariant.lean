import SectorLisp.LogicalProperties

namespace SectorLisp.Lisp

/-- Common branch proofs for the four generated mutual recursors. -/
macro "invariant_branches" : tactic => `(tactic| (
  next st s env result lookup =>
    intro valid liveE liveEnv
    exact ⟨valid, keeps_refl _, assoc_live lookup valid liveEnv⟩
  next st e args env value rest fields argsFields =>
    intro valid liveE liveEnv
    have args := fetch_live valid liveE fields
    exact ⟨valid, keeps_refl _, (fetch_live valid args.2 argsFields).1⟩
  next st st1 e args env value events h' next' root' fields conditional collected conditionalIH =>
    intro valid liveE liveEnv
    have argsLive := (fetch_live valid liveE fields).2
    obtain ⟨valid1, kept, liveValue⟩ := conditionalIH valid argsLive liveEnv
    obtain ⟨valid', lower, live', agree, trees⟩ :=
      C.heapCollect_valid collected valid1 kept.1 liveValue
    exact ⟨valid', ⟨lower, fun a ha => (agree a ha).trans (kept.2 a ha)⟩, live'⟩
  next st st1 st2 e fn args env values result ev1 ev2 h' next' root' fields notQuote notCond arguments applied collected argumentsIH appliedIH =>
    intro valid liveE liveEnv
    have inputs := fetch_live valid liveE fields
    obtain ⟨valid1, kept1, liveValues⟩ := argumentsIH valid inputs.2 liveEnv
    obtain ⟨valid2, kept2, liveResult⟩ := appliedIH valid1
      (oldPtr_mono kept1.1 inputs.1) liveValues (oldPtr_mono kept1.1 liveEnv)
    have kept := keeps_trans kept1 kept2
    obtain ⟨valid', lower, live', agree, trees⟩ :=
      C.heapCollect_valid collected valid2 kept.1 liveResult
    exact ⟨valid', ⟨lower, fun a ha => (agree a ha).trans (kept.2 a ha)⟩, live'⟩
  next st env =>
    intro valid liveArgs liveEnv
    exact ⟨valid, keeps_refl _, trivial⟩
  next st st1 st2 args e oldTail env value ignored tail values ev1 ev2 fields head tailFields remaining headIH remainingIH =>
    intro valid liveArgs liveEnv
    have inputs := fetch_live valid liveArgs fields
    obtain ⟨valid1, kept1, liveValue⟩ := headIH valid inputs.1 liveEnv
    have tailLive := (fetch_live valid1 (oldPtr_mono kept1.1 liveArgs) tailFields).2
    obtain ⟨valid2, kept2, liveValues⟩ := remainingIH valid1 tailLive
      (oldPtr_mono kept1.1 liveEnv)
    exact ⟨alloc_valid valid2 (oldPtr_mono kept2.1 liveValue) liveValues,
      keeps_trans (keeps_trans kept1 kept2) (alloc_keeps st2 value values),
      by change st2.next < st2.next + 1; omega⟩
  next st st1 st2 clauses clause rest test payload env predicate bodyTail body bodyRest ignored result ev1 ev2 fields testFields tested positive afterTest bodyFields chosen testedIH chosenIH =>
    intro valid liveClauses liveEnv
    have clauseLive := (fetch_live valid liveClauses fields).1
    have testLive := (fetch_live valid clauseLive testFields).1
    obtain ⟨valid1, kept1, livePredicate⟩ := testedIH valid testLive liveEnv
    have bodyTailLive := (fetch_live valid1 (oldPtr_mono kept1.1 clauseLive) afterTest).2
    have bodyLive := (fetch_live valid1 bodyTailLive bodyFields).1
    obtain ⟨valid2, kept2, liveResult⟩ := chosenIH valid1 bodyLive
      (oldPtr_mono kept1.1 liveEnv)
    exact ⟨valid2, keeps_trans kept1 kept2, liveResult⟩
  next st st1 st2 clauses clause rest test payload env ignored tail result ev1 ev2 fields testFields tested afterTest remaining testedIH remainingIH =>
    intro valid liveClauses liveEnv
    have clauseLive := (fetch_live valid liveClauses fields).1
    have testLive := (fetch_live valid clauseLive testFields).1
    obtain ⟨valid1, kept1, livePredicate⟩ := testedIH valid testLive liveEnv
    have tailLive := (fetch_live valid1 (oldPtr_mono kept1.1 liveClauses) afterTest).2
    obtain ⟨valid2, kept2, liveResult⟩ := remainingIH valid1 tailLive
      (oldPtr_mono kept1.1 liveEnv)
    exact ⟨valid2, keeps_trans kept1 kept2, liveResult⟩
  next st st1 st2 fn args env tag fnTail params bodyTail body rest extended result events fields paramsFields bodyFields paired evaluated evaluatedIH =>
    intro valid liveFn liveArgs liveEnv
    have fnTailLive := (fetch_live valid liveFn fields).2
    have parts := fetch_live valid fnTailLive paramsFields
    have bodyLive := (fetch_live valid parts.2 bodyFields).1
    obtain ⟨valid1, kept1, liveExtended⟩ := pairlis_valid paired valid parts.1 liveArgs liveEnv
    obtain ⟨valid2, kept2, liveResult⟩ := evaluatedIH valid1
      (oldPtr_mono kept1.1 bodyLive) liveExtended
    exact ⟨valid2, keeps_trans kept1 kept2, liveResult⟩
  next st st1 st2 s args env fn result ev1 ev2 above resolved applied resolvedIH appliedIH =>
    intro valid liveFn liveArgs liveEnv
    obtain ⟨valid1, kept1, liveResolved⟩ := resolvedIH valid liveFn liveEnv
    obtain ⟨valid2, kept2, liveResult⟩ := appliedIH valid1 liveResolved
      (oldPtr_mono kept1.1 liveArgs) (oldPtr_mono kept1.1 liveEnv)
    exact ⟨valid2, keeps_trans kept1 kept2, liveResult⟩
  next st args env p tail q rest fields tailFields =>
    intro valid liveFn liveArgs liveEnv
    refine ⟨valid, keeps_refl _, ?_⟩
    unfold eqResult
    split <;> trivial
  next st args env p tail q rest fields tailFields =>
    intro valid liveFn liveArgs liveEnv
    have inputs := fetch_live valid liveArgs fields
    have qLive := (fetch_live valid inputs.2 tailFields).1
    exact ⟨alloc_valid valid inputs.1 qLive, alloc_keeps st p q,
      by change st.next < st.next + 1; omega⟩
  next st args env p rest fields =>
    intro valid liveFn liveArgs liveEnv
    refine ⟨valid, keeps_refl _, ?_⟩
    cases p <;> trivial
  next st args env p rest x y fields objectFields =>
    intro valid liveFn liveArgs liveEnv
    have objectLive := (fetch_live valid liveArgs fields).1
    exact ⟨valid, keeps_refl _, (fetch_live valid objectLive objectFields).1⟩
  next st args env p rest x y fields objectFields =>
    intro valid liveFn liveArgs liveEnv
    have objectLive := (fetch_live valid liveArgs fields).1
    exact ⟨valid, keeps_refl _, (fetch_live valid objectLive objectFields).2⟩
  next st st1 args env value result readable built =>
    intro valid liveFn liveArgs liveEnv
    obtain ⟨valid', kept, live, tree⟩ := buildTree_valid built valid
    exact ⟨valid', kept, live⟩
  next st args env p rest value fields tree =>
    intro valid liveFn liveArgs liveEnv
    exact ⟨valid, keeps_refl _, trivial⟩
  next st env =>
    intro valid liveFn liveArgs liveEnv
    exact ⟨valid, keeps_refl _, trivial⟩
))

theorem eval_valid (cfg : Builtins) {st st' : State} {e env result : Ptr} {events}
    (run : Eval cfg st e env st' result events) :
    Valid st → OldPtr st.next e → OldPtr st.next env →
      Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result := by
  refine Eval.rec
    (motive_1 := fun st e env st' result _ _ =>
      Valid st → OldPtr st.next e → OldPtr st.next env →
        Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result)
    (motive_2 := fun st args env st' result _ _ =>
      Valid st → OldPtr st.next args → OldPtr st.next env →
        Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result)
    (motive_3 := fun st clauses env st' result _ _ =>
      Valid st → OldPtr st.next clauses → OldPtr st.next env →
        Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result)
    (motive_4 := fun st fn args env st' result _ _ =>
      Valid st → OldPtr st.next fn → OldPtr st.next args → OldPtr st.next env →
        Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  invariant_branches

theorem evlis_valid (cfg : Builtins) {st st' : State} {args env result : Ptr} {events}
    (run : Evlis cfg st args env st' result events) :
    Valid st → OldPtr st.next args → OldPtr st.next env →
      Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result := by
  refine Evlis.rec
    (motive_1 := fun st e env st' result _ _ =>
      Valid st → OldPtr st.next e → OldPtr st.next env →
        Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result)
    (motive_2 := fun st args env st' result _ _ =>
      Valid st → OldPtr st.next args → OldPtr st.next env →
        Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result)
    (motive_3 := fun st clauses env st' result _ _ =>
      Valid st → OldPtr st.next clauses → OldPtr st.next env →
        Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result)
    (motive_4 := fun st fn args env st' result _ _ =>
      Valid st → OldPtr st.next fn → OldPtr st.next args → OldPtr st.next env →
        Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  invariant_branches

theorem evcon_valid (cfg : Builtins) {st st' : State} {clauses env result : Ptr} {events}
    (run : Evcon cfg st clauses env st' result events) :
    Valid st → OldPtr st.next clauses → OldPtr st.next env →
      Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result := by
  refine Evcon.rec
    (motive_1 := fun st e env st' result _ _ =>
      Valid st → OldPtr st.next e → OldPtr st.next env →
        Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result)
    (motive_2 := fun st args env st' result _ _ =>
      Valid st → OldPtr st.next args → OldPtr st.next env →
        Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result)
    (motive_3 := fun st clauses env st' result _ _ =>
      Valid st → OldPtr st.next clauses → OldPtr st.next env →
        Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result)
    (motive_4 := fun st fn args env st' result _ _ =>
      Valid st → OldPtr st.next fn → OldPtr st.next args → OldPtr st.next env →
        Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  invariant_branches

theorem apply_valid (cfg : Builtins) {st st' : State} {fn args env result : Ptr} {events}
    (run : Apply cfg st fn args env st' result events) :
    Valid st → OldPtr st.next fn → OldPtr st.next args → OldPtr st.next env →
      Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result := by
  refine Apply.rec
    (motive_1 := fun st e env st' result _ _ =>
      Valid st → OldPtr st.next e → OldPtr st.next env →
        Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result)
    (motive_2 := fun st args env st' result _ _ =>
      Valid st → OldPtr st.next args → OldPtr st.next env →
        Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result)
    (motive_3 := fun st clauses env st' result _ _ =>
      Valid st → OldPtr st.next clauses → OldPtr st.next env →
        Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result)
    (motive_4 := fun st fn args env st' result _ _ =>
      Valid st → OldPtr st.next fn → OldPtr st.next args → OldPtr st.next env →
        Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  invariant_branches

/-- Every live result has a finite tree, while the stronger statement above
also retains pointer identity for every caller root older than its entry. -/
theorem eval_result_represents {cfg st st' e env result events}
    (run : Eval cfg st e env st' result events) (valid : Valid st)
    (liveE : OldPtr st.next e) (liveEnv : OldPtr st.next env) :
    ∃ v, Represents st'.heap result v := by
  obtain ⟨valid', kept, live⟩ := eval_valid cfg run valid liveE liveEnv
  exact heapInvariant_represents valid' live

end SectorLisp.Lisp

#print axioms SectorLisp.Lisp.eval_valid
#print axioms SectorLisp.Lisp.evlis_valid
#print axioms SectorLisp.Lisp.evcon_valid
#print axioms SectorLisp.Lisp.apply_valid
#print axioms SectorLisp.Lisp.eval_result_represents
