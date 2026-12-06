import SectorLisp.MeteredWord

namespace SectorLisp.Word.Metered
open C

/-- Live encoded inputs in a valid heap, without a resource-safety premise. -/
def LiveCall (h : Lisp.State) : Call → Prop
  | .eval e env => ∃ p a, e = encodePtr p ∧ env = encodePtr a ∧
      OldPtr h.next p ∧ OldPtr h.next a
  | .evlis args env => ∃ p a, args = encodePtr p ∧ env = encodePtr a ∧
      OldPtr h.next p ∧ OldPtr h.next a
  | .evcon clauses env => ∃ p a, clauses = encodePtr p ∧ env = encodePtr a ∧
      OldPtr h.next p ∧ OldPtr h.next a
  | .apply fn args env => ∃ f p a, fn = encodePtr f ∧ args = encodePtr p ∧ env = encodePtr a ∧
      OldPtr h.next f ∧ OldPtr h.next p ∧ OldPtr h.next a

def Supported (st : State) (call : Call) : Prop :=
  ∃ h, Matches st h ∧ Lisp.Valid h ∧ LiveCall h call

theorem matched_nonpositive {st : State} {h : Lisp.State} (matched : Matches st h) : st.cx ≤ 0 := by
  rw [matched.1]
  unfold frontier
  omega

/-- Existing refinement derives the intermediate heap and caller-root lifetime.
It does not assume the output validity needed by subsequent metered calls. -/
theorem run_restores {cfg st call st' result events meter}
    (run : Run cfg st call st' result events meter) {h : Lisp.State}
    (matched : Matches st h) (valid : Lisp.Valid h) (live : LiveCall h call) :
    ∃ h' p, Matches st' h' ∧ Lisp.Valid h' ∧ Lisp.Keeps h h' ∧
      result = encodePtr p ∧ OldPtr h'.next p ∧ st'.cx ≤ st.cx := by
  have exec := run_erases run
  have answer : ∃ h' p, Matches st' h' ∧ Lisp.Valid h' ∧ Lisp.Keeps h h' ∧
      result = encodePtr p ∧ OldPtr h'.next p := by
    cases call with
    | eval e env =>
      obtain ⟨p, a, ep, ea, lp, la⟩ := live
      obtain ⟨h', root, evaluated, matched', eq⟩ :=
        Word.eval_refines cfg exec h p a matched valid ep ea lp la
      obtain ⟨v, kept, lr⟩ := Lisp.eval_valid cfg evaluated valid lp la
      exact ⟨h', root, matched', v, kept, eq, lr⟩
    | evlis args env =>
      obtain ⟨p, a, ep, ea, lp, la⟩ := live
      obtain ⟨h', root, evaluated, matched', eq⟩ :=
        Word.evlis_refines cfg exec h p a matched valid ep ea lp la
      obtain ⟨v, kept, lr⟩ := Lisp.evlis_valid cfg evaluated valid lp la
      exact ⟨h', root, matched', v, kept, eq, lr⟩
    | evcon clauses env =>
      obtain ⟨p, a, ep, ea, lp, la⟩ := live
      obtain ⟨h', root, evaluated, matched', eq⟩ :=
        Word.evcon_refines cfg exec h p a matched valid ep ea lp la
      obtain ⟨v, kept, lr⟩ := Lisp.evcon_valid cfg evaluated valid lp la
      exact ⟨h', root, matched', v, kept, eq, lr⟩
    | apply fn args env =>
      obtain ⟨f, p, a, ef, ep, ea, lf, lp, la⟩ := live
      obtain ⟨h', root, evaluated, matched', eq⟩ :=
        Word.apply_refines cfg exec h f p a matched valid ef ep ea lf lp la
      obtain ⟨v, kept, lr⟩ := Lisp.apply_valid cfg evaluated valid lf lp la
      exact ⟨h', root, matched', v, kept, eq, lr⟩
  obtain ⟨h', p, matched', valid', kept, eq, lp⟩ := answer
  refine ⟨h', p, matched', valid', kept, eq, lp, ?_⟩
  rw [matched'.1, matched.1]
  have order := kept.1
  unfold frontier
  omega

theorem buildTree_within {st v st' result meter} (run : BuildTree st v st' result meter) :
    st.cx ≤ 0 → Within st.cx meter st'.cx := by
  induction run with
  | atom st s => intro upper; exact within_enter (within_idle _ upper)
  | @cons st st1 st2 x y p q mp mq hp hq ihp ihq =>
    intro upper
    have bp := ihp upper
    have bq := ihq bp.2.1
    exact within_enter (within_seq bp (within_seq bq (within_cons _ bq.2.1)))

theorem pairlis_within {st params args env st' result meter}
    (run : Pairlis st params args env st' result meter) :
    st.cx ≤ 0 → Within st.cx meter st'.cx := by
  induction run with
  | nil st args env => intro upper; exact within_enter (within_idle _ upper)
  | @bindingFirst st st1 st2 params args env p ps q qs tail meter fp fq allocated rest ih =>
    intro upper
    subst st1
    have first := within_cons st.cx upper
    have recursive := ih first.2.1
    exact within_enter (within_seq first (within_seq recursive (within_cons _ recursive.2.1)))
  | @tailFirst st st1 params args env p ps q qs tail meter fp fq rest ih =>
    intro upper
    have recursive := ih upper
    have first := within_cons st1.cx recursive.2.1
    have second := within_cons (st1.cx - 2) first.2.1
    have joined := within_enter (within_seq recursive (within_seq first second))
    exact joined

theorem collect_within {mark st x st' result meter} (run : Collect mark st x st' result meter)
    (order : st.cx ≤ frontier mark) (upper : st.cx ≤ 0) : Within st.cx meter st'.cx := by
  cases run with
  | run gc counter => exact within_collect order upper counter

/-- A cumulative allocation count bounds every procedure/Cons frontier and each
physical GC scratch frontier of a supported execution. Reclaimed space is never
subtracted from the count, so this bounds all intermediate states. -/
theorem run_within {cfg st call st' result events meter}
    (run : Run cfg st call st' result events meter) :
    Supported st call → Within st.cx meter st'.cx := by
  induction run with
  | symbol positive lookup =>
    rintro ⟨h, matched, valid, live⟩
    exact within_idle _ (matched_nonpositive matched)
  | quoted fields args =>
    rintro ⟨h, matched, valid, live⟩
    exact within_enter (within_idle _ (matched_nonpositive matched))
  | @conditional st st1 st2 e args env value result events mark m1 m2 fields saved condition collected ih =>
    rintro ⟨h, matched, valid, expression, environment, eEq, envEq, liveE, liveEnv⟩
    rw [eEq] at fields
    obtain ⟨tag, args', found, tagEq, argsEq, liveTag, liveArgs⟩ := fields_decode matched valid liveE fields
    have childLive : LiveCall h (.evcon args env) := ⟨args', environment, argsEq, envEq, liveArgs, liveEnv⟩
    have first := ih ⟨h, matched, valid, childLive⟩
    obtain ⟨h1, p, matched1, valid1, kept1, rootEq, liveP, lower⟩ := run_restores condition matched valid childLive
    have second := collect_within collected (by rw [← saved]; exact lower) first.2.1
    exact within_enter (within_seq first second)
  | @application st st1 st2 st3 e fn args env values result root ev1 ev2 mark m1 m2 m3
      fields nq nc saved arguments applied collected iha ihp =>
    rintro ⟨h, matched, valid, expression, environment, eEq, envEq, liveE, liveEnv⟩
    rw [eEq] at fields
    obtain ⟨function, args', found, fnEq, argsEq, liveFn, liveArgs⟩ := fields_decode matched valid liveE fields
    have argsLive : LiveCall h (.evlis args env) := ⟨args', environment, argsEq, envEq, liveArgs, liveEnv⟩
    have first := iha ⟨h, matched, valid, argsLive⟩
    obtain ⟨h1, values', matched1, valid1, kept1, valuesEq, liveValues, lower1⟩ := run_restores arguments matched valid argsLive
    have applyLive : LiveCall h1 (.apply fn values env) :=
      ⟨function, values', environment, fnEq, valuesEq, envEq,
        oldPtr_mono kept1.1 liveFn, liveValues, oldPtr_mono kept1.1 liveEnv⟩
    have second := ihp ⟨h1, matched1, valid1, applyLive⟩
    obtain ⟨h2, p, matched2, valid2, kept2, rootEq, liveP, lower2⟩ := run_restores applied matched1 valid1 applyLive
    have third := collect_within collected (by rw [← saved]; omega) second.2.1
    exact within_enter (within_seq first (within_seq second third))
  | argumentsNil st env =>
    rintro ⟨h, matched, valid, live⟩
    exact within_enter (within_idle _ (matched_nonpositive matched))
  | @argumentsCons st st1 st2 args e oldTail env value ignored tail values ev1 ev2 m1 m2
      fields head tailFields remaining ihh iht =>
    rintro ⟨h, matched, valid, arguments, environment, argsEq, envEq, liveArgs, liveEnv⟩
    rw [argsEq] at fields
    obtain ⟨expression, oldTail', found, eEq, tailEq, liveE, liveOldTail⟩ := fields_decode matched valid liveArgs fields
    have headLive : LiveCall h (.eval e env) := ⟨expression, environment, eEq, envEq, liveE, liveEnv⟩
    have first := ihh ⟨h, matched, valid, headLive⟩
    obtain ⟨h1, p, matched1, valid1, kept1, valueEq, liveP, lower1⟩ := run_restores head matched valid headLive
    rw [argsEq] at tailFields
    obtain ⟨ignored', tail', foundTail, ignoredEq, tailEq', liveIgnored, liveTail⟩ :=
      fields_decode matched1 valid1 (oldPtr_mono kept1.1 liveArgs) tailFields
    have tailLive : LiveCall h1 (.evlis tail env) :=
      ⟨tail', environment, tailEq', envEq, liveTail, oldPtr_mono kept1.1 liveEnv⟩
    have second := iht ⟨h1, matched1, valid1, tailLive⟩
    exact within_enter (within_seq first (within_seq second (within_cons _ second.2.1)))
  | @selected st st1 st2 clauses clause rest test payload env predicate bodyTail body bodyRest ignored
      result ev1 ev2 m1 m2 fields testFields tested positive afterTest bodyFields chosen iht ihb =>
    rintro ⟨h, matched, valid, conditions, environment, clausesEq, envEq, liveClauses, liveEnv⟩
    rw [clausesEq] at fields
    obtain ⟨clause', rest', found, clauseEq, restEq, liveClause, liveRest⟩ := fields_decode matched valid liveClauses fields
    rw [clauseEq] at testFields
    obtain ⟨test', payload', foundTest, testEq, payloadEq, liveTest, livePayload⟩ := fields_decode matched valid liveClause testFields
    have testLive : LiveCall h (.eval test env) := ⟨test', environment, testEq, envEq, liveTest, liveEnv⟩
    have first := iht ⟨h, matched, valid, testLive⟩
    obtain ⟨h1, p, matched1, valid1, kept1, predicateEq, liveP, lower1⟩ := run_restores tested matched valid testLive
    rw [clauseEq] at afterTest
    obtain ⟨ignored', bodyTail', foundAfter, ignoredEq, bodyTailEq, liveIgnored, liveBodyTail⟩ :=
      fields_decode matched1 valid1 (oldPtr_mono kept1.1 liveClause) afterTest
    rw [bodyTailEq] at bodyFields
    obtain ⟨body', bodyRest', foundBody, bodyEq, bodyRestEq, liveBody, liveBodyRest⟩ := fields_decode matched1 valid1 liveBodyTail bodyFields
    have bodyLive : LiveCall h1 (.eval body env) := ⟨body', environment, bodyEq, envEq, liveBody, oldPtr_mono kept1.1 liveEnv⟩
    exact within_enter (within_seq first (ihb ⟨h1, matched1, valid1, bodyLive⟩))
  | @skipped st st1 st2 clauses clause rest test payload env ignored tail result ev1 ev2 m1 m2
      fields testFields tested afterTest remaining iht ihr =>
    rintro ⟨h, matched, valid, conditions, environment, clausesEq, envEq, liveClauses, liveEnv⟩
    rw [clausesEq] at fields
    obtain ⟨clause', rest', found, clauseEq, restEq, liveClause, liveRest⟩ := fields_decode matched valid liveClauses fields
    rw [clauseEq] at testFields
    obtain ⟨test', payload', foundTest, testEq, payloadEq, liveTest, livePayload⟩ := fields_decode matched valid liveClause testFields
    have testLive : LiveCall h (.eval test env) := ⟨test', environment, testEq, envEq, liveTest, liveEnv⟩
    have first := iht ⟨h, matched, valid, testLive⟩
    obtain ⟨h1, p, matched1, valid1, kept1, predicateEq, liveP, lower1⟩ := run_restores tested matched valid testLive
    rw [clausesEq] at afterTest
    obtain ⟨ignored', tail', foundAfter, ignoredEq, tailEq, liveIgnored, liveTail⟩ :=
      fields_decode matched1 valid1 (oldPtr_mono kept1.1 liveClauses) afterTest
    have tailLive : LiveCall h1 (.evcon tail env) := ⟨tail', environment, tailEq, envEq, liveTail, oldPtr_mono kept1.1 liveEnv⟩
    exact within_enter (within_seq first (ihr ⟨h1, matched1, valid1, tailLive⟩))
  | @anonymous st st1 st2 fn args env tag fnTail params bodyTail body rest extended result events m1 m2
      fields paramsFields bodyFields paired evaluated ih =>
    rintro ⟨h, matched, valid, function, arguments, environment, fnEq, argsEq, envEq, liveFn, liveArgs, liveEnv⟩
    rw [fnEq] at fields
    obtain ⟨tag', fnTail', found, tagEq, fnTailEq, liveTag, liveFnTail⟩ := fields_decode matched valid liveFn fields
    rw [fnTailEq] at paramsFields
    obtain ⟨parameters, bodyTail', foundParams, paramsEq, bodyTailEq, liveParams, liveBodyTail⟩ := fields_decode matched valid liveFnTail paramsFields
    rw [bodyTailEq] at bodyFields
    obtain ⟨body', rest', foundBody, bodyEq, restEq, liveBody, liveRest⟩ := fields_decode matched valid liveBodyTail bodyFields
    obtain ⟨h1, extended', paired', matched1, extendedEq⟩ := Word.pairlis_refines (pairlis_erases paired)
      h parameters arguments environment matched valid paramsEq argsEq envEq liveParams liveArgs liveEnv
    obtain ⟨valid1, kept1, liveExtended⟩ := Lisp.pairlis_valid paired' valid liveParams liveArgs liveEnv
    have bodyLive : LiveCall h1 (.eval body extended) :=
      ⟨body', extended', bodyEq, extendedEq, oldPtr_mono kept1.1 liveBody, liveExtended⟩
    exact within_enter (within_seq (pairlis_within paired (matched_nonpositive matched))
      (ih ⟨h1, matched1, valid1, bodyLive⟩))
  | @resolve st st1 st2 s args env fn result ev1 ev2 m1 m2 above evaluated applied ihe iha =>
    rintro ⟨h, matched, valid, function, arguments, environment, fnEq, argsEq, envEq, liveFn, liveArgs, liveEnv⟩
    have evalLive : LiveCall h (.eval s env) := ⟨function, environment, fnEq, envEq, liveFn, liveEnv⟩
    have first := ihe ⟨h, matched, valid, evalLive⟩
    obtain ⟨h1, function', matched1, valid1, kept1, resultEq, liveFunction, lower1⟩ := run_restores evaluated matched valid evalLive
    have applyLive : LiveCall h1 (.apply fn args env) :=
      ⟨function', arguments, environment, resultEq, argsEq, envEq, liveFunction,
        oldPtr_mono kept1.1 liveArgs, oldPtr_mono kept1.1 liveEnv⟩
    exact within_enter (within_seq first (iha ⟨h1, matched1, valid1, applyLive⟩))
  | eq fields tail =>
    rintro ⟨h, matched, valid, live⟩
    exact within_enter (within_idle _ (matched_nonpositive matched))
  | cons fields tail =>
    rintro ⟨h, matched, valid, live⟩
    exact within_enter (within_cons _ (matched_nonpositive matched))
  | atom fields =>
    rintro ⟨h, matched, valid, live⟩
    exact within_enter (within_idle _ (matched_nonpositive matched))
  | car fields pair =>
    rintro ⟨h, matched, valid, live⟩
    exact within_enter (within_idle _ (matched_nonpositive matched))
  | cdr fields pair =>
    rintro ⟨h, matched, valid, live⟩
    exact within_enter (within_idle _ (matched_nonpositive matched))
  | readObject readable built =>
    rintro ⟨h, matched, valid, live⟩
    exact within_enter (buildTree_within built (matched_nonpositive matched))
  | printObject fields tree =>
    rintro ⟨h, matched, valid, live⟩
    exact within_enter (within_idle _ (matched_nonpositive matched))
  | printLine st env =>
    rintro ⟨h, matched, valid, live⟩
    exact within_enter (within_idle _ (matched_nonpositive matched))

theorem run_frontiers_ram {cfg st call st' result events meter}
    (run : Run cfg st call st' result events meter) {h : Lisp.State}
    (matched : Matches st h) (valid : Lisp.Valid h) (live : LiveCall h call)
    (capacity : h.next + meter.allocations ≤ 8192) :
    -16384 ≤ st'.cx ∧ st'.cx ≤ 0 ∧
      ∀ cx, cx ∈ meter.counters → -16384 ≤ cx ∧ cx ≤ 0 := by
  have bound := run_within run ⟨h, matched, valid, live⟩
  rw [matched.1] at bound
  exact within_ram bound capacity

end SectorLisp.Word.Metered

#print axioms SectorLisp.Word.Metered.run_restores
#print axioms SectorLisp.Word.Metered.buildTree_within
#print axioms SectorLisp.Word.Metered.pairlis_within
#print axioms SectorLisp.Word.Metered.collect_within
#print axioms SectorLisp.Word.Metered.run_within
#print axioms SectorLisp.Word.Metered.run_frontiers_ram
