# Evaluator atom bounds and pre-call GC budgets

This layer separates atom-code bounds, finite tree representation and physical
GC resources. An integer code bound does not assert that a code is an interned
symbol start or that a terminating symbol string exists.

`AtomBounds` defines bounds on pointers, trees and all stored heap fields.
Logical GC and its actual compaction preserve them under either recursive order.
BuildTree, Assoc and both Pairlis allocation orders preserve the same bound.
`EvalAtoms` proves preservation by all four mutually recursive Lisp procedures.
The configured truth code must fit, and every object supplied by a READ event
must contain bounded atom codes. PRINT observations are derived from evaluation;
no bound on the output trace is assumed to prove this property.

For any valid dense chronological heap with frontier n, `HeapTreeBounds` derives
a represented finite tree for every live root, with depth at most n and cons
count strictly below 2^n. This includes shared DAGs whose repeated references
are duplicated by collection. `WordAtoms` transfers the property to successful
signed-word Eval, Evlis, Evcon and Apply runs, preserving exact root identity,
complete layout, caller cells and bounded atoms in the entire output heap.

`GcHeapBudget` supplies a deliberately conservative sufficient pre-call budget:

- fuel > n;
- n + 2^n <= 8192 temporary cons cells;
- frameBytes * (n + 1) <= availableBytes.

From the pre-call heap, layout, live/bounded root and these scalar inequalities,
every order-selection policy succeeds. The conclusion derives an actual checked
collector run, its signed 32-bit operands and access values, finite RAM bounds
for every collector event and every descending move load/store, the parameterized
frame budget, the exact root identity and the complete post-move heap encoding.
It also preserves the old caller region and bounded atoms. No successful GC run,
returned tree or semantic preservation result is an input premise.

The exponential budget is optional and conservative: n=12 already permits
4096 unfolded cells, whereas n=13 fails this worst-case RAM condition. It is not
a restriction of the language domain. Existing GC theorems retain their sharper
actual-tree-size premise, so a separately established smaller expansion bound
can permit larger heaps. Atom-only and old-root collections often need no copies.

## Remaining resource obligations

These results establish compositional call-boundary facts. They do not establish
a whole-program allocation/recursion budget from Lisp syntax or an execution
certificate. Such a budget must account for evaluator/Assoc/Pairlis/reader frames,
all temporary allocations and every nested collection, rather than merely bound
the final heap. Lisp may diverge; finite execution refinement is partial correctness.
Actual compiler and 8086 stack frames are still unverified. `frameBytes` remains
an explicit ABI parameter. Character-level READ/PRINT, interning, symbol capacity,
protected memory and BIOS/boot contracts remain separate open obligations.

## Accepted remote host evidence

The five modules passed as `atom-bounds-r1-v1`, `eval-atoms-r1-v1`,
`heap-tree-bounds-r1-v2`, `gc-heap-budget-r1-v3` and `word-atoms-r1-v1`.
`eval-resources-audit-r1-v1` checked all 116 selected project declarations.
The six full logs contain 132 declaration dependency records, all restricted
to Lean's standard `propext`, `Classical.choice` and `Quot.sound` dependencies.
Earlier failed attempts are retained separately and are not accepted artifacts.

Every accepted artifact was pulled from remote host with receipt-hash verification.
`evidence/eval-resources-artifact-archive.json` binds immutable artifact copies
and a source bundle at the integrated audit input commit. Source/import pins,
the successful receipts, full logs, structured dependency audit and the current
verification report are snapshotted under `evidence/eval-resources-*`.
