# Full-language semantic coverage requirements

This matrix describes required coverage, not passing results. The definitive
execution evidence is the remote host log, source hashes and receipt. A valid full-language
form rejected by today's subset compiler remains incomplete.

| Source relation / rule family | Required cases | Current milestone |
| --- | --- | --- |
| Eval.nil | NIL and empty list | executable corpus |
| Eval.symbol | intern identity, bound/unbound, dynamic lookup, shadowing | executable corpus |
| Eval.quoted | atoms, numeric symbols, proper/nested lists, shared literals | executable corpus |
| Eval.conditional | true/false, short circuit, no match, nested COND, current-heap reread | ordinary cases executable; raw reread fixture required |
| Eval.application | left-to-right arguments, saved mark, outer collection, result relocation | executable corpus |
| Evlis.nil / cons | zero/multiple arguments, saved tail, allocation order, side effects | ordinary cases executable; I/O and raw saved-tail fixtures required |
| Evcon.selected / skipped | chosen body only, predicate effects, reread clause/tail | ordinary cases executable; effect/raw fixtures required |
| Apply.anonymous | direct lambda, lambda data, ignored tag, constructed and returned functions | pending |
| Apply.resolve | recursion, mutual recursion, dynamic function values and shadowing | static cases executable; dynamic cases pending |
| Apply.eq | atom identity, cell identity, sharing and identity changed by GC | executable corpus |
| Apply.cons | fresh allocation, CAR/CDR fields, heap bound, nested/shared results | executable corpus |
| Apply.atom | NIL, symbol, cons | executable corpus |
| Apply.car / cdr | proper values and actual raw atomic field reads | cons cases executable; atomic fixtures pending |
| Apply.read | atoms/lists, existing/new intern, whitespace, lookahead/cache, effects and frontier | pending |
| Apply.print | atom/NIL/list/dotted pair/newline, nested effects, exact raw result | pending |
| builtinKind | exact canonical tags and noncanonical interval dispatch | canonical cases executable; raw offset fixtures pending |
| Pairlis / Assoc | parameter order, extra/duplicate parameters, dynamic environment, function shadow | ordinary cases executable; full binding behavior pending |
| CarFirstHeapCollect | old identity, car-first scratch allocation, relocated pointers, expanded sharing | executable corpus |
| Reader / printer / BIOS | keyboard sequence, echoed bytes, requests/order, BP/world/name state, INT/IRET | pending explicit fixture profiles |

Both finite successful evaluations and expected errors must be tested. Divergence
uses a fuel-limited observation and must never be labeled a semantic error merely
because fuel expires. Testing representative cases for every rule is achievable;
exhaustively testing every possible Lisp program is not.
