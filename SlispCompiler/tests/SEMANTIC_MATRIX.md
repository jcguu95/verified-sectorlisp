# Full-language semantic coverage requirements

Every row has executable full-compiler cases. This is a rule-family inventory,
not a claim that every possible program was tested or that the source relations
were proved to agree with the machine. The collected remote host receipt and reports
supply the pass/fail status. `coverage.json` maps the older inventory onto actual
full-suite case identifiers.

| Source relation / rule family | Representative full-suite cases |
| --- | --- |
| Eval.nil | nil.lisp; nil-binding-does-not-override |
| Eval.symbol | free-variable-dynamic-lookup.lisp; variable-shadow-and-restore.lisp; builtin-symbol-variable-lookup |
| Eval.quoted | quoted-nested-list.lisp; eq-distinct-quoted-lists.lisp; quote-ignores-extra-expressions |
| Eval.conditional | branch-false-then-true.lisp; branch-short-circuit.lisp; conditional-effects-and-short-circuit |
| Eval.application | extra-argument-effect; extra-primitive-argument-effect; changed-expression-header-fallback |
| Evlis.nil / cons | zero-parameter-function.lisp; parameter-order.lisp; evlis-saved-tail |
| Evcon.selected / skipped | evcon-current-clause-reread; evcon-current-tail-reread; cond-ignores-extra-clause-expressions |
| Apply.anonymous | anonymous-lambda; returned-function; constructed-function; ignored-lambda-tag; operator-is-not-evaluated |
| Apply.resolve | recursive-first-atom.lisp; mutual-recursion.lisp; function-as-argument; function-name-shadowing |
| Apply.eq | eq-symbol.lisp; eq-fresh-cells.lisp; gc-aliases-distinguished-by-eq.lisp |
| Apply.cons | cons.lisp; shared-returned-aliases-and-gc.lisp; recursive-list-copy.lisp |
| Apply.atom | atom-nil.lisp; atom-list.lisp; atom-no-arguments-raw |
| Apply.car / cdr | car.lisp; cdr.lisp; atomic-car-A; atomic-cdr-NIL |
| Apply.read | read-symbol; read-list; read-nested-list; read-new-name; read-repeated-intern; read-dynamic-function-body |
| Apply.print | print-symbol; print-nil; print-list; print-dotted-pair; print-newline; nested-print; print-read |
| builtinKind | canonical primitive tests; builtin-interval-* for noncanonical interval dispatch |
| Pairlis / Assoc | duplicate-parameter-binding; extra-argument-effect; program-duplicate-names-last-wins; function-name-shadowing |
| CarFirstHeapCollect | old-quoted-aliases-keep-identity.lisp; gc-aliases-distinguished-by-eq.lisp; shared-returned-aliases-and-gc.lisp |
| Reader / printer / BIOS | read-whitespace; read-delimiter-cache; reader-case-sensitive; read-print-recursion |
| Code as data | constructed-function; read-dynamic-function-body; metacircular-evaluator |

There are 128 unique full-suite cases, each checked with AF false and true,
for 256 model checks. The independent x86 run uses those same 128 images.
The initial 104 checks overlap this suite and are not added to its case count.
Five native capacity cases cover recursive stack, printer stack, cons heap,
token scratch heap and Intern symbol storage; additional compilation checks
reject invalid pointers/layouts and excessive machine code.

The full compiler deliberately keeps the original runtime for dynamic code.
Mutation tests exercise an explicitly broader machine firmware profile, beyond
the concrete preserving PRINT relation. Partial atomic reads, insufficient
Pairlis arguments, unbound lookup and unmatched COND must not be mislabeled as
successful typed derivations. The original computed-function-position inventory
entry is outside the finite Pairlis domain; operator-is-not-evaluated tests the
corresponding successful assembly rule instead.

Resource terminals, failed decoding, exhausted input and fuel exhaustion are
reported separately. Fuel exhaustion is not a semantic error. Finite tests
cover all declared rule families, but cannot exhaust all Lisp programs or
replace the future correctness proof.
