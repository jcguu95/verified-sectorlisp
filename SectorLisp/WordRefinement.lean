import SectorLisp.WordBasic

namespace SectorLisp.Word
open C

/-- The shared proof steps for the generated mutual word-evaluator recursors. -/
macro "word_refinement_branches " cfg:ident : tactic => `(tactic| (
  next =>
    intro st s env result nonnegative lookup h expression environment matched valid
      input envEq liveE liveEnv
    rw [input] at nonnegative lookup
    obtain ⟨symbol, atomEq⟩ := encode_nonnegative.mp nonnegative
    subst expression
    obtain ⟨p, looked, rootEq⟩ := assoc_refines lookup matched.2 valid environment envEq liveEnv
    exact ⟨h, p, .symbol looked, matched, rootEq⟩
  next =>
    intro st e args env value rest fields argsFields h expression environment matched valid
      input envEq liveE liveEnv
    rw [input] at fields
    obtain ⟨tag, arguments, found, tagEq, argsEq, liveTag, liveArgs⟩ :=
      fields_decode matched valid liveE fields
    have tagIs : tag = .atom ($cfg).quoteTag := encodePtr_injective tagEq.symm
    subst tag
    rw [argsEq] at argsFields
    obtain ⟨p, tail, foundArgs, rootEq, tailEq, liveP, liveTail⟩ :=
      fields_decode matched valid liveArgs argsFields
    exact ⟨h, p, .quoted found foundArgs, matched, rootEq⟩
  next =>
    intro st st1 st2 e args env value result events mark fields saved conditional collected
      conditionalIH h expression environment matched valid input envEq liveE liveEnv
    have markEq : mark = h.next := by
      have counter := matched.1
      rw [saved] at counter
      unfold frontier at counter
      omega
    subst mark
    rw [input] at fields
    obtain ⟨tag, arguments, found, tagEq, argsEq, liveTag, liveArgs⟩ :=
      fields_decode matched valid liveE fields
    have tagIs : tag = .atom ($cfg).condTag := encodePtr_injective tagEq.symm
    subst tag
    obtain ⟨h1, p, evaluated, matched1, rootEq⟩ :=
      conditionalIH h arguments environment matched valid argsEq envEq liveArgs liveEnv
    obtain ⟨valid1, kept1, liveP⟩ := Lisp.evcon_valid _ evaluated valid liveArgs liveEnv
    obtain ⟨h2, root, gc, matched2, resultEq, valid2, liveRoot, agree⟩ :=
      collect_refines collected matched1 valid1 kept1.1 rootEq liveP
    exact ⟨h2, root, .conditional found evaluated gc, matched2, resultEq⟩
  next =>
    intro st st1 st2 st3 e fn args env values result root ev1 ev2 mark fields notQuote notCond
      saved arguments applied collected argumentsIH appliedIH
      h expression environment matched valid input envEq liveE liveEnv
    have markEq : mark = h.next := by
      have counter := matched.1
      rw [saved] at counter
      unfold frontier at counter
      omega
    subst mark
    rw [input] at fields
    obtain ⟨function, args', found, fnEq, argsEq, liveFn, liveArgs⟩ :=
      fields_decode matched valid liveE fields
    have notQuote' : function ≠ .atom ($cfg).quoteTag := by
      intro same; apply notQuote; rw [fnEq, same]; rfl
    have notCond' : function ≠ .atom ($cfg).condTag := by
      intro same; apply notCond; rw [fnEq, same]; rfl
    obtain ⟨h1, values', evaluated, matched1, valuesEq⟩ :=
      argumentsIH h args' environment matched valid argsEq envEq liveArgs liveEnv
    obtain ⟨valid1, kept1, liveValues⟩ := Lisp.evlis_valid _ evaluated valid liveArgs liveEnv
    obtain ⟨h2, p, application, matched2, resultEq⟩ :=
      appliedIH h1 function values' environment matched1 valid1 fnEq valuesEq envEq
        (oldPtr_mono kept1.1 liveFn) liveValues (oldPtr_mono kept1.1 liveEnv)
    obtain ⟨valid2, kept2, liveP⟩ := Lisp.apply_valid _ application valid1
      (oldPtr_mono kept1.1 liveFn) liveValues (oldPtr_mono kept1.1 liveEnv)
    have kept := Lisp.keeps_trans kept1 kept2
    obtain ⟨h3, p', gc, matched3, rootEq, valid3, liveRoot, agree⟩ :=
      collect_refines collected matched2 valid2 kept.1 resultEq liveP
    exact ⟨h3, p', .application found notQuote' notCond' evaluated application gc,
      matched3, rootEq⟩
  next =>
    intro st env h arguments environment matched valid input envEq liveArgs liveEnv
    have nil : arguments = .atom 0 := encode_zero.mp input.symm
    subst arguments
    exact ⟨h, .atom 0, .nil h environment, matched, rfl⟩
  next =>
    intro st st1 st2 args e oldTail env value ignored tail values ev1 ev2 fields head
      tailFields remaining headIH remainingIH h arguments environment matched valid
      input envEq liveArgs liveEnv
    rw [input] at fields
    obtain ⟨expression, oldTail', found, eEq, oldTailEq, liveE, liveOldTail⟩ :=
      fields_decode matched valid liveArgs fields
    obtain ⟨h1, p, evaluated, matched1, valueEq⟩ :=
      headIH h expression environment matched valid eEq envEq liveE liveEnv
    obtain ⟨valid1, kept1, liveP⟩ := Lisp.eval_valid _ evaluated valid liveE liveEnv
    rw [input] at tailFields
    obtain ⟨ignored', tail', foundTail, ignoredEq, tailEq, liveIgnored, liveTail⟩ :=
      fields_decode matched1 valid1 (oldPtr_mono kept1.1 liveArgs) tailFields
    obtain ⟨h2, ps, evaluatedTail, matched2, valuesEq⟩ :=
      remainingIH h1 tail' environment matched1 valid1 tailEq envEq liveTail
        (oldPtr_mono kept1.1 liveEnv)
    have allocated := alloc_matches matched2 p ps
    refine ⟨Lisp.alloc h2 p ps, .cell h2.next, .cons found evaluated foundTail evaluatedTail,
      ?_, allocated.2⟩
    rw [valueEq, valuesEq]
    exact allocated.1
  next =>
    intro st st1 st2 clauses clause rest test payload env predicate bodyTail body bodyRest
      ignored result ev1 ev2 fields testFields tested positive afterTest bodyFields chosen
      testedIH chosenIH h conditions environment matched valid input envEq liveClauses liveEnv
    rw [input] at fields
    obtain ⟨clause', rest', found, clauseEq, restEq, liveClause, liveRest⟩ :=
      fields_decode matched valid liveClauses fields
    rw [clauseEq] at testFields
    obtain ⟨test', payload', foundTest, testEq, payloadEq, liveTest, livePayload⟩ :=
      fields_decode matched valid liveClause testFields
    obtain ⟨h1, predicate', tested', matched1, predicateEq⟩ :=
      testedIH h test' environment matched valid testEq envEq liveTest liveEnv
    obtain ⟨valid1, kept1, livePredicate⟩ := Lisp.eval_valid _ tested' valid liveTest liveEnv
    have positive' : predicate' ≠ .atom 0 := by
      intro same; apply positive; rw [predicateEq, same]; rfl
    rw [clauseEq] at afterTest
    obtain ⟨ignored', bodyTail', foundAfter, ignoredEq, bodyTailEq, liveIgnored, liveBodyTail⟩ :=
      fields_decode matched1 valid1 (oldPtr_mono kept1.1 liveClause) afterTest
    rw [bodyTailEq] at bodyFields
    obtain ⟨body', bodyRest', foundBody, bodyEq, bodyRestEq, liveBody, liveBodyRest⟩ :=
      fields_decode matched1 valid1 liveBodyTail bodyFields
    obtain ⟨h2, p, chosen', matched2, rootEq⟩ :=
      chosenIH h1 body' environment matched1 valid1 bodyEq envEq liveBody
        (oldPtr_mono kept1.1 liveEnv)
    exact ⟨h2, p, .selected found foundTest tested' positive' foundAfter foundBody chosen',
      matched2, rootEq⟩
  next =>
    intro st st1 st2 clauses clause rest test payload env ignored tail result ev1 ev2
      fields testFields tested afterTest remaining testedIH remainingIH
      h conditions environment matched valid input envEq liveClauses liveEnv
    rw [input] at fields
    obtain ⟨clause', rest', found, clauseEq, restEq, liveClause, liveRest⟩ :=
      fields_decode matched valid liveClauses fields
    rw [clauseEq] at testFields
    obtain ⟨test', payload', foundTest, testEq, payloadEq, liveTest, livePayload⟩ :=
      fields_decode matched valid liveClause testFields
    obtain ⟨h1, predicate', tested', matched1, predicateEq⟩ :=
      testedIH h test' environment matched valid testEq envEq liveTest liveEnv
    have nil : predicate' = .atom 0 := encode_zero.mp predicateEq.symm
    subst predicate'
    obtain ⟨valid1, kept1, livePredicate⟩ := Lisp.eval_valid _ tested' valid liveTest liveEnv
    rw [input] at afterTest
    obtain ⟨ignored', tail', foundAfter, ignoredEq, tailEq, liveIgnored, liveTail⟩ :=
      fields_decode matched1 valid1 (oldPtr_mono kept1.1 liveClauses) afterTest
    obtain ⟨h2, p, remaining', matched2, rootEq⟩ :=
      remainingIH h1 tail' environment matched1 valid1 tailEq envEq liveTail
        (oldPtr_mono kept1.1 liveEnv)
    exact ⟨h2, p, .skipped found foundTest tested' foundAfter remaining', matched2, rootEq⟩
  next =>
    intro st st1 st2 fn args env tag fnTail params bodyTail body rest extended result events
      fields paramsFields bodyFields paired evaluated evaluatedIH
      h function arguments environment matched valid fnEq argsEq envEq liveFn liveArgs liveEnv
    rw [fnEq] at fields
    obtain ⟨tag', fnTail', found, tagEq, fnTailEq, liveTag, liveFnTail⟩ :=
      fields_decode matched valid liveFn fields
    rw [fnTailEq] at paramsFields
    obtain ⟨params', bodyTail', foundParams, paramsEq, bodyTailEq, liveParams, liveBodyTail⟩ :=
      fields_decode matched valid liveFnTail paramsFields
    rw [bodyTailEq] at bodyFields
    obtain ⟨body', rest', foundBody, bodyEq, restEq, liveBody, liveRest⟩ :=
      fields_decode matched valid liveBodyTail bodyFields
    obtain ⟨h1, extended', paired', matched1, extendedEq⟩ :=
      pairlis_refines paired h params' arguments environment matched valid paramsEq argsEq envEq
        liveParams liveArgs liveEnv
    obtain ⟨valid1, kept1, liveExtended⟩ := Lisp.pairlis_valid paired' valid liveParams liveArgs liveEnv
    obtain ⟨h2, p, evaluated', matched2, rootEq⟩ :=
      evaluatedIH h1 body' extended' matched1 valid1 bodyEq extendedEq
        (oldPtr_mono kept1.1 liveBody) liveExtended
    exact ⟨h2, p, .anonymous found foundParams foundBody paired' evaluated', matched2, rootEq⟩
  next =>
    intro st st1 st2 s args env fn result ev1 ev2 above resolved applied resolvedIH appliedIH
      h function arguments environment matched valid fnEq argsEq envEq liveFn liveArgs liveEnv
    have nonnegative : 0 ≤ encodePtr function := by rw [← fnEq]; omega
    obtain ⟨symbol, atomEq⟩ := encode_nonnegative.mp nonnegative
    subst function
    have above' : ($cfg).resolveAbove < symbol := by
      rw [fnEq] at above
      change (($cfg).resolveAbove : Int) < (symbol : Int) at above
      omega
    obtain ⟨h1, function', resolved', matched1, resolvedEq⟩ :=
      resolvedIH h (.atom symbol) environment matched valid fnEq envEq liveFn liveEnv
    obtain ⟨valid1, kept1, liveResolved⟩ := Lisp.eval_valid _ resolved' valid liveFn liveEnv
    obtain ⟨h2, p, applied', matched2, rootEq⟩ :=
      appliedIH h1 function' arguments environment matched1 valid1 resolvedEq argsEq envEq
        liveResolved (oldPtr_mono kept1.1 liveArgs) (oldPtr_mono kept1.1 liveEnv)
    exact ⟨h2, p, .resolve above' resolved' applied', matched2, rootEq⟩
  next =>
    intro st args env p tail q rest fields tailFields
      h function arguments environment matched valid fnEq argsEq envEq liveFn liveArgs liveEnv
    have builtin : function = .atom ($cfg).eqTag := encodePtr_injective fnEq.symm
    subst function
    rw [argsEq] at fields
    obtain ⟨p', tail', found, pEq, tailEq, liveP, liveTail⟩ := fields_decode matched valid liveArgs fields
    rw [tailEq] at tailFields
    obtain ⟨q', rest', foundTail, qEq, restEq, liveQ, liveRest⟩ := fields_decode matched valid liveTail tailFields
    refine ⟨h, Lisp.eqResult $cfg p' q', .eq found foundTail, matched, ?_⟩
    rw [pEq, qEq]
    exact eq_result $cfg p' q'
  next =>
    intro st args env p tail q rest fields tailFields
      h function arguments environment matched valid fnEq argsEq envEq liveFn liveArgs liveEnv
    have builtin : function = .atom ($cfg).consTag := encodePtr_injective fnEq.symm
    subst function
    rw [argsEq] at fields
    obtain ⟨p', tail', found, pEq, tailEq, liveP, liveTail⟩ := fields_decode matched valid liveArgs fields
    rw [tailEq] at tailFields
    obtain ⟨q', rest', foundTail, qEq, restEq, liveQ, liveRest⟩ := fields_decode matched valid liveTail tailFields
    have allocated := alloc_matches matched p' q'
    refine ⟨Lisp.alloc h p' q', .cell h.next, .cons found foundTail, ?_, allocated.2⟩
    rw [pEq, qEq]
    exact allocated.1
  next =>
    intro st args env p rest fields
      h function arguments environment matched valid fnEq argsEq envEq liveFn liveArgs liveEnv
    have builtin : function = .atom ($cfg).atomTag := encodePtr_injective fnEq.symm
    subst function
    rw [argsEq] at fields
    obtain ⟨p', rest', found, pEq, restEq, liveP, liveRest⟩ := fields_decode matched valid liveArgs fields
    refine ⟨h, Lisp.atomResult $cfg p', .atom found, matched, ?_⟩
    rw [pEq]
    exact atom_result $cfg p'
  next =>
    intro st args env p rest x y fields objectFields
      h function arguments environment matched valid fnEq argsEq envEq liveFn liveArgs liveEnv
    have builtin : function = .atom ($cfg).carTag := encodePtr_injective fnEq.symm
    subst function
    rw [argsEq] at fields
    obtain ⟨p', rest', found, pEq, restEq, liveP, liveRest⟩ := fields_decode matched valid liveArgs fields
    rw [pEq] at objectFields
    obtain ⟨x', y', foundObject, xEq, yEq, liveX, liveY⟩ := fields_decode matched valid liveP objectFields
    exact ⟨h, x', .car found foundObject, matched, xEq⟩
  next =>
    intro st args env p rest x y fields objectFields
      h function arguments environment matched valid fnEq argsEq envEq liveFn liveArgs liveEnv
    have builtin : function = .atom ($cfg).cdrTag := encodePtr_injective fnEq.symm
    subst function
    rw [argsEq] at fields
    obtain ⟨p', rest', found, pEq, restEq, liveP, liveRest⟩ := fields_decode matched valid liveArgs fields
    rw [pEq] at objectFields
    obtain ⟨x', y', foundObject, xEq, yEq, liveX, liveY⟩ := fields_decode matched valid liveP objectFields
    exact ⟨h, y', .cdr found foundObject, matched, yEq⟩
  next =>
    intro st st1 args env value result readable built
      h function arguments environment matched valid fnEq argsEq envEq liveFn liveArgs liveEnv
    have builtin : function = .atom ($cfg).readTag := encodePtr_injective fnEq.symm
    subst function
    obtain ⟨h1, p, built', matched1, rootEq⟩ := buildTree_refines built h matched valid
    exact ⟨h1, p, .readObject readable built', matched1, rootEq⟩
  next =>
    intro st args env p rest value fields tree
      h function arguments environment matched valid fnEq argsEq envEq liveFn liveArgs liveEnv
    have builtin : function = .atom ($cfg).printTag := encodePtr_injective fnEq.symm
    subst function
    rw [argsEq] at fields
    obtain ⟨p', rest', found, pEq, restEq, liveP, liveRest⟩ := fields_decode matched valid liveArgs fields
    rw [pEq] at tree
    exact ⟨h, .atom 0, .printObject found (tree_decode matched valid liveP tree), matched, rfl⟩
  next =>
    intro st env h function arguments environment matched valid fnEq argsEq envEq liveFn liveArgs liveEnv
    have builtin : function = .atom ($cfg).printTag := encodePtr_injective fnEq.symm
    have nil : arguments = .atom 0 := encode_zero.mp argsEq.symm
    subst function
    subst arguments
    exact ⟨h, .atom 0, .printLine h environment, matched, rfl⟩
))

theorem eval_refines (cfg : Lisp.Builtins) {st st' : State} {e env result : Int} {events}
    (run : Eval cfg st e env st' result events) :
    ∀ (h : Lisp.State) (expression environment : Ptr), Matches st h → Lisp.Valid h →
      e = encodePtr expression → env = encodePtr environment → OldPtr h.next expression → OldPtr h.next environment →
      ∃ h' p, Lisp.Eval cfg h expression environment h' p events ∧ Matches st' h' ∧ result = encodePtr p := by
  refine Eval.rec
    (motive_1 := fun st e env st' result events _ =>
      ∀ (h : Lisp.State) (expression environment : Ptr), Matches st h → Lisp.Valid h →
        e = encodePtr expression → env = encodePtr environment → OldPtr h.next expression → OldPtr h.next environment →
        ∃ h' p, Lisp.Eval cfg h expression environment h' p events ∧ Matches st' h' ∧ result = encodePtr p)
    (motive_2 := fun st e env st' result events _ =>
      ∀ (h : Lisp.State) (arguments environment : Ptr), Matches st h → Lisp.Valid h →
        e = encodePtr arguments → env = encodePtr environment → OldPtr h.next arguments → OldPtr h.next environment →
        ∃ h' p, Lisp.Evlis cfg h arguments environment h' p events ∧ Matches st' h' ∧ result = encodePtr p)
    (motive_3 := fun st e env st' result events _ =>
      ∀ (h : Lisp.State) (conditions environment : Ptr), Matches st h → Lisp.Valid h →
        e = encodePtr conditions → env = encodePtr environment → OldPtr h.next conditions → OldPtr h.next environment →
        ∃ h' p, Lisp.Evcon cfg h conditions environment h' p events ∧ Matches st' h' ∧ result = encodePtr p)
    (motive_4 := fun st fn args env st' result events _ =>
      ∀ (h : Lisp.State) (function arguments environment : Ptr), Matches st h → Lisp.Valid h →
        fn = encodePtr function → args = encodePtr arguments → env = encodePtr environment → OldPtr h.next function → OldPtr h.next arguments → OldPtr h.next environment →
        ∃ h' p, Lisp.Apply cfg h function arguments environment h' p events ∧ Matches st' h' ∧ result = encodePtr p)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  word_refinement_branches cfg

theorem evlis_refines (cfg : Lisp.Builtins) {st st' : State} {args env result : Int} {events}
    (run : Evlis cfg st args env st' result events) :
    ∀ (h : Lisp.State) (arguments environment : Ptr), Matches st h → Lisp.Valid h →
      args = encodePtr arguments → env = encodePtr environment → OldPtr h.next arguments → OldPtr h.next environment →
      ∃ h' p, Lisp.Evlis cfg h arguments environment h' p events ∧ Matches st' h' ∧ result = encodePtr p := by
  refine Evlis.rec
    (motive_1 := fun st e env st' result events _ =>
      ∀ (h : Lisp.State) (expression environment : Ptr), Matches st h → Lisp.Valid h →
        e = encodePtr expression → env = encodePtr environment → OldPtr h.next expression → OldPtr h.next environment →
        ∃ h' p, Lisp.Eval cfg h expression environment h' p events ∧ Matches st' h' ∧ result = encodePtr p)
    (motive_2 := fun st e env st' result events _ =>
      ∀ (h : Lisp.State) (arguments environment : Ptr), Matches st h → Lisp.Valid h →
        e = encodePtr arguments → env = encodePtr environment → OldPtr h.next arguments → OldPtr h.next environment →
        ∃ h' p, Lisp.Evlis cfg h arguments environment h' p events ∧ Matches st' h' ∧ result = encodePtr p)
    (motive_3 := fun st e env st' result events _ =>
      ∀ (h : Lisp.State) (conditions environment : Ptr), Matches st h → Lisp.Valid h →
        e = encodePtr conditions → env = encodePtr environment → OldPtr h.next conditions → OldPtr h.next environment →
        ∃ h' p, Lisp.Evcon cfg h conditions environment h' p events ∧ Matches st' h' ∧ result = encodePtr p)
    (motive_4 := fun st fn args env st' result events _ =>
      ∀ (h : Lisp.State) (function arguments environment : Ptr), Matches st h → Lisp.Valid h →
        fn = encodePtr function → args = encodePtr arguments → env = encodePtr environment → OldPtr h.next function → OldPtr h.next arguments → OldPtr h.next environment →
        ∃ h' p, Lisp.Apply cfg h function arguments environment h' p events ∧ Matches st' h' ∧ result = encodePtr p)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  word_refinement_branches cfg

theorem evcon_refines (cfg : Lisp.Builtins) {st st' : State} {clauses env result : Int} {events}
    (run : Evcon cfg st clauses env st' result events) :
    ∀ (h : Lisp.State) (conditions environment : Ptr), Matches st h → Lisp.Valid h →
      clauses = encodePtr conditions → env = encodePtr environment → OldPtr h.next conditions → OldPtr h.next environment →
      ∃ h' p, Lisp.Evcon cfg h conditions environment h' p events ∧ Matches st' h' ∧ result = encodePtr p := by
  refine Evcon.rec
    (motive_1 := fun st e env st' result events _ =>
      ∀ (h : Lisp.State) (expression environment : Ptr), Matches st h → Lisp.Valid h →
        e = encodePtr expression → env = encodePtr environment → OldPtr h.next expression → OldPtr h.next environment →
        ∃ h' p, Lisp.Eval cfg h expression environment h' p events ∧ Matches st' h' ∧ result = encodePtr p)
    (motive_2 := fun st e env st' result events _ =>
      ∀ (h : Lisp.State) (arguments environment : Ptr), Matches st h → Lisp.Valid h →
        e = encodePtr arguments → env = encodePtr environment → OldPtr h.next arguments → OldPtr h.next environment →
        ∃ h' p, Lisp.Evlis cfg h arguments environment h' p events ∧ Matches st' h' ∧ result = encodePtr p)
    (motive_3 := fun st e env st' result events _ =>
      ∀ (h : Lisp.State) (conditions environment : Ptr), Matches st h → Lisp.Valid h →
        e = encodePtr conditions → env = encodePtr environment → OldPtr h.next conditions → OldPtr h.next environment →
        ∃ h' p, Lisp.Evcon cfg h conditions environment h' p events ∧ Matches st' h' ∧ result = encodePtr p)
    (motive_4 := fun st fn args env st' result events _ =>
      ∀ (h : Lisp.State) (function arguments environment : Ptr), Matches st h → Lisp.Valid h →
        fn = encodePtr function → args = encodePtr arguments → env = encodePtr environment → OldPtr h.next function → OldPtr h.next arguments → OldPtr h.next environment →
        ∃ h' p, Lisp.Apply cfg h function arguments environment h' p events ∧ Matches st' h' ∧ result = encodePtr p)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  word_refinement_branches cfg

theorem apply_refines (cfg : Lisp.Builtins) {st st' : State} {fn args env result : Int} {events}
    (run : Apply cfg st fn args env st' result events) :
    ∀ (h : Lisp.State) (function arguments environment : Ptr), Matches st h → Lisp.Valid h →
      fn = encodePtr function → args = encodePtr arguments → env = encodePtr environment → OldPtr h.next function → OldPtr h.next arguments → OldPtr h.next environment →
      ∃ h' p, Lisp.Apply cfg h function arguments environment h' p events ∧ Matches st' h' ∧ result = encodePtr p := by
  refine Apply.rec
    (motive_1 := fun st e env st' result events _ =>
      ∀ (h : Lisp.State) (expression environment : Ptr), Matches st h → Lisp.Valid h →
        e = encodePtr expression → env = encodePtr environment → OldPtr h.next expression → OldPtr h.next environment →
        ∃ h' p, Lisp.Eval cfg h expression environment h' p events ∧ Matches st' h' ∧ result = encodePtr p)
    (motive_2 := fun st e env st' result events _ =>
      ∀ (h : Lisp.State) (arguments environment : Ptr), Matches st h → Lisp.Valid h →
        e = encodePtr arguments → env = encodePtr environment → OldPtr h.next arguments → OldPtr h.next environment →
        ∃ h' p, Lisp.Evlis cfg h arguments environment h' p events ∧ Matches st' h' ∧ result = encodePtr p)
    (motive_3 := fun st e env st' result events _ =>
      ∀ (h : Lisp.State) (conditions environment : Ptr), Matches st h → Lisp.Valid h →
        e = encodePtr conditions → env = encodePtr environment → OldPtr h.next conditions → OldPtr h.next environment →
        ∃ h' p, Lisp.Evcon cfg h conditions environment h' p events ∧ Matches st' h' ∧ result = encodePtr p)
    (motive_4 := fun st fn args env st' result events _ =>
      ∀ (h : Lisp.State) (function arguments environment : Ptr), Matches st h → Lisp.Valid h →
        fn = encodePtr function → args = encodePtr arguments → env = encodePtr environment → OldPtr h.next function → OldPtr h.next arguments → OldPtr h.next environment →
        ∃ h' p, Lisp.Apply cfg h function arguments environment h' p events ∧ Matches st' h' ∧ result = encodePtr p)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  word_refinement_branches cfg

theorem eval_correspondence {cfg st st' e env result events}
    (run : Eval cfg st e env st' result events) {h : Lisp.State} {expression environment : Ptr}
    (matched : Matches st h) (valid : Lisp.Valid h)
    (input : e = encodePtr expression) (envEq : env = encodePtr environment)
    (liveE : OldPtr h.next expression) (liveEnv : OldPtr h.next environment) :
    ∃ h' p v, Lisp.Eval cfg h expression environment h' p events ∧ Matches st' h' ∧
      result = encodePtr p ∧ Lisp.Valid h' ∧ Lisp.Keeps h h' ∧ OldPtr h'.next p ∧
      Represents h'.heap p v ∧ CRepresents st'.memory result v := by
  obtain ⟨h', p, evaluated, matched', rootEq⟩ :=
    eval_refines cfg run h expression environment matched valid input envEq liveE liveEnv
  obtain ⟨valid', kept, live⟩ := Lisp.eval_valid cfg evaluated valid liveE liveEnv
  obtain ⟨v, tree⟩ := heapInvariant_represents valid' live
  refine ⟨h', p, v, evaluated, matched', rootEq, valid', kept, live, tree, ?_⟩
  rw [rootEq]
  exact tree_encode matched'.2 tree

end SectorLisp.Word

#print axioms SectorLisp.Word.eval_refines
#print axioms SectorLisp.Word.evlis_refines
#print axioms SectorLisp.Word.evcon_refines
#print axioms SectorLisp.Word.apply_refines
#print axioms SectorLisp.Word.eval_correspondence

