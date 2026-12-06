# Whole-evaluator allocation metering

The instrumented word evaluator retains all eighteen concrete rules, raw integer
EQ, both Pairlis orders, object I/O events, live-memory GC and its actual move.
Its constructors contain operations rather than validity, safety or semantic
postconditions. A typed call tag represents Eval, Evlis, Evcon and Apply in one
inductive relation, preserving their recursive control graph.

An allocation meter charges every Cons and every temporary GC scratch cell.
Reclaimed cells never reduce the cumulative charge. It records procedure input
and return counters, helper Cons counters and the scratch counter before each
move. Sequential composition adds charges; a caller adds a frame above the peak
of its nested procedures. Assoc, Pairlis and object BuildTree are instrumented.
The current frame field counts this instrumented call graph; field access and
character I/O helper calls need explicit lowering before a C/ABI frame claim.
The abstract frame meter does not yet lower to compiler/8086 stack bytes.
Character parser/printer, interning, bestline and BIOS work remain outside the
object I/O boundary; those operations must acquire their own resource traces.

The frontier theorem starts with the existing supported domain: a valid dense
chronological heap, its complete word encoding, and live encoded arguments.
Intermediate validity and caller-root lifetime are derived from the existing
word refinement; they are not supplied as per-step resource assumptions.
For initial frontier n and cumulative charge c, every recorded counter lies
between -2*(n+c) and zero. Thus n+c <= 8192 is a sufficient bound for all recorded
frontiers, including temporary GC scratch. It constrains the execution's whole
allocation history, not only the final live heap.

Remaining proof work connects this certificate to all individual memory events,
scalar operands and nested frame accesses. Each concrete machine execution must
refine an instrumented trace carrying its own charge and frame peak. Finite run
refinement is partial correctness; no claim that all Lisp programs terminate is
made. The meter must not be inferred from an unrelated cheaper execution with
the same output. Separate compilation and fixed binary obligations remain open.

The concrete CONS/QUOTE witness has cumulative charge four: two Evlis argument
cells, one result Cons and one scratch Cons. Its erasure is the original exact
word execution, with final root -16 and eight live cells. The RAM-frontier proof
uses the initial seven cells plus all four charges, rather than the final eight.

The next per-access proof must propagate residual budgets to recursive calls,
use each actual scratch frontier to bound GC events and integer operands, and
combine heap atom bounds with live encoded Field/Cons inputs. A final-frontier
bound alone must not certify all memory reads or actual stack accesses.

## Accepted remote host evidence

The five source modules passed `allocation-meter-r1-v1`, `metered-word-r1-v1`,
`word-meter-bounds-r1-v1`, `meter-coverage-r1-v1` and `meter-example-r1-v1`.
All checks ran on remote host. `allocation-meter-audit-r1-v1` checked 143 selected project
declarations; the six logs have 170 declaration dependency records, using only
Lean's standard `propext`, `Classical.choice` and `Quot.sound`. Erasure and
coverage themselves have no axiom dependencies. No local Lean execution,
unproved declarations or new axioms were used.

Accepted artifacts were pulled with receipt-hash verification. Immutable copies
and a source bundle at audit input commit 894319aa4cc79bd4016ecfd0bb364c1704f07026
are bound by `evidence/allocation-meter-artifact-archive.json`. Receipts, full
logs, structured axiom checks, source/import pins and the verification report
are retained in `evidence/allocation-meter-*`. The report keeps the complete
per-access/scalar/stack resource result and fixed binary result unverified.
