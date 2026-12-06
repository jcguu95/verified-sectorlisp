# Verification plan

Lean runs only on remote host through `the remote verification setup`. Every accepted milestone
includes source-bound receipts, downloaded artifact hashes and an axiom audit.
The local Mac holds committed sources and controls remote host; it never runs Lean.

## Active goal: fixed 8086 machine refinement

The user replaced the earlier goal with this order: pin the actual binary,
model its instruction subset, prove its collector, then prove its evaluator.
Existing Lisp proofs remain reusable foundations. New work must connect to
the actual fixed bytes. Whole C-model event/scalar expansion is deferred.
Machine, stack, symbols, character I/O, BIOS and boot assumptions remain open.
See [machine plan](machine-refinement.md).

## Completed foundations

- Tree representation, executable fuel-bounded copying, frame preservation,
  sharing counterexample and an unfolded-tree allocation bound.
- The C epilogue's signed two-word move, including overlapping regions.
- Pointer preadjustment, a conditional staging-to-tree theorem, finite RAM and
  32-bit arithmetic bounds, plus a concrete physical-layout witness.
- Persistent remote Lean server editing and independent batch verification.

## Completed milestone: recursive collector bridge (car before cdr)

1. **remote host checked:** Prove successful abstract copying returns only old or newly allocated scratch
   references, with a closed output region. Derive `RegionRep` from the actual
   copy run rather than assuming it.
2. **remote host checked:** Define a fuel-bounded signed-word collector that reads the live memory and
   performs the two `Cons` writes before returning the adjusted pointer.
   State the recursive argument order explicitly. Prove fresh scratch writes
   preserve source words and establish `StagedLayout`.
3. **remote host checked:** Combine collector correspondence, semantic preservation and the existing
   epilogue theorem. Obtain an end-to-end tree result from an initially valid
   source heap, sufficient fuel and capacity.
4. **remote host checked:** Check a shared-DAG execution and audit all theorem dependencies on remote host.

The signed-word collector now establishes the staging and region conditions
from its input heap. See [the checked scope](recursive-gc.md). The accepted
verification report binds successful source/artifact jobs; development failures
are retained separately.

## Completed milestone: the other recursive order

- **remote host checked:** Heap/tree mirror lemmas and preservation of depth/cell count.
- **remote host checked:** Cdr-first live-word recursion, source preservation, staging
  refinement and an end-to-end tree theorem with sufficient fuel.
- **remote host checked:** Check the original shared DAG under both fixed orders and audit the integrated
  modules. Record different physical layouts without assuming EQ equivalence.

## Completed milestone: finite mixed-order traces and resource conditions

- **remote host checked:** A live-word execution relation permits either argument order
  independently at each copied node; every finite execution preserves the
  represented tree after compaction.
- **remote host checked:** Load/store events all lie in the actual finite RAM interval
  under a temporary-allocation bound.
- **remote host checked:** Live recursive frame depth and a parameterized finite frame
  budget. Byte-size/ABI assumptions remain explicit until machine stack lowering.
- **remote host checked:** The sixteen-event genuinely mixed witness and the integrated module
  audit. The isolated recovery's source/runtime/artifact checks are retained.

## Completed milestone: policy totality and integer operands

- **remote host checked:** Every order-selection policy succeeds with sufficient depth fuel from a
  valid source, rather than only quantifying over finite execution derivations.
- **remote host checked:** Explicit atom bounds imply per-event stored/loaded values and every arithmetic
  operand/return pointer fit the specified C int range.
- **remote host checked:** The combined `GcFinite.lean` theorem, concrete alternating-depth
  witness and whole-project audit. Successful jobs are `gc-policy-r1-v2`,
  `gc-int32-r1-v1`, `gc-finite-r1-v2` and `gc-finite-audit-r1-v1`; source-bound
  artifacts and the full dependency audit are retained in `evidence/`.
- Keep actual ABI/machine stack lowering open for the fixed binary refinement;
  the parameterized frame-budget theorem is not a machine stack execution proof.

## Current milestone: evaluator semantics and preserved input invariants

- **remote host checked foundations:** Immutable Cons allocation derives finite tree
  representation and old-region closure. Complete compaction restores a dense
  heap, a fresh frontier and the real source-word encoding. Every mixed-order
  GC execution, and every bounded executable policy, preserves the full heap
  invariant and all caller roots older than the saved mark. The exact shared
  witness permits subsequent evaluator allocation. All four foundation modules
  and the integrated audit passed; see [scope and evidence](evaluator-heap.md).
- **remote host checked:** Heap-aware operational rules make dynamic application and raw
  pointer EQ explicit. The live-word collector refines their logical GC boundary.
- **remote host checked:** BuildTree, Assoc and both Pairlis allocation orders preserve
  valid heaps. Mutual induction proves Eval, Evlis, Evcon and Apply preserve
  caller cells and return live pointers; finite tree representation follows.
  See [scope and evidence](lisp-evaluator-invariants.md).
- **remote host checked:** An independent signed-word evaluator refines all four language
  procedures, with exact root identity, matching object I/O events, complete
  output layout and caller-root preservation. Its constructors use current-memory
  operations and the actual collector/move; see [scope](word-evaluator.md).
- **remote host checked:** Atom bounds are preserved by logical GC, compaction, BuildTree,
  Assoc, both Pairlis orders and all four Lisp/signed-word evaluator procedures.
  Every live tree has depth at most the heap frontier n and fewer than 2^n
  unfolded cons cells. READ atom bounds and the truth-code bound are explicit.
- **remote host checked:** A heap-derived pre-call budget supplies collector totality,
  checked integer operands, every GC/move RAM access, full layout and caller roots.
  See [precise resource scope](evaluator-resources.md).
- **remote host checked:** Instrument all word evaluator rules with cumulative allocation
  charges and recorded counters, including temporary GC scratch, both Pairlis
  orders, Assoc and object BuildTree. Erasure and coverage against the
  existing word relations are proved, and every recorded frontier follows from
  one initial allocation budget; see [meter scope](allocation-meter.md).
- **remote host checked:** Actual scratch capacity derives per-frame GC integer checks
  and RAM bounds. Trace descending move reads/writes with updated memory, derive
  bounded scratch source words from GC, and check local Field/Cons operands.
  Residual budgets flow through sequential calls; see [access scope](actual-access-bounds.md).
- **remote host checked:** Chronological access traces for all eighteen evaluator rules,
  unchanged meters, erasure and coverage; helper Assoc/tree/collector and
  BuildTree/both-Pairlis trace safety. See [trace scope](access-traces.md).
- Connect the whole-program certificate to every individual memory event,
  scalar operand and recursion frame, including character reader/printer and
  symbol operations. Lower the resulting trace to the fixed machine model.
- Explicitly model supported symbols and I/O; prove pure operations separately
  from environment contracts and do not hide BIOS behavior in a semantic premise.
- Complete C sequencing and symbol-table obligations before claiming compiled-C
  correctness. A word interpreter alone is not a verified C parser/compiler.

The remaining procedure, symbol/I/O and separate C/8086 source obligations are
recorded in [the evaluator correspondence design](evaluator-semantics-design.md).

## Final milestone: fixed 8086 binary refinement

- Pin the actual 8086 binary and build a register/memory/BIOS model. Connect its
  collector and evaluator to the established semantic boundary. The C model's
  32-bit integers do not stand in for the binary's 16-bit machine state.

Each milestone is a separate reviewable commit. If a proof establishes only a
conditional bridge, its remaining hypotheses are recorded here and in the
corresponding scope document; the binary remains unverified until the final
machine refinement is checked.
