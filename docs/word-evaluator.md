# Signed-word evaluator correspondence

The independent word model contains only integer memory and the signed
allocation counter. Its procedure constructors perform current-memory loads,
two predecrement Cons writes, recursive calls, raw integer comparisons and the
existing live-word collector followed by the descending epilogue move.
They contain no language derivation or semantic postcondition as a premise.

The checked `eval_refines`, `evlis_refines`, `evcon_refines`, and `apply_refines`
use the generated mutual induction principles. Starting from a valid dense
chronological heap, its complete word encoding and live input pointers, every
successful finite word derivation yields a heap-aware Lisp derivation with the
same object I/O events and exact encoded result pointer. `eval_correspondence`
also derives output heap validity, preservation of caller cells, a live result,
and matching finite tree observations in the abstract heap and concrete memory.

The proof includes symbols via Assoc, QUOTE, COND, dynamic anonymous application,
named-function resolution, Evlis, both Pairlis allocation orders, EQ, CONS,
ATOM, CAR, CDR, object READ allocation, object PRINT and newline. EQ continues
to observe cons identity, including changes of sharing caused by GC. Intermediate
reads after nested Eval use the returned current memory and preserved caller roots.

The concrete example evaluates `(CONS (QUOTE T) (QUOTE NIL))` from seven input
cons cells. Argument evaluation allocates two cells; CONS allocates one more;
GC copies the result to scratch and moves it to the saved frontier. The final
root is word -16 / cell 7 and the frontier is eight cells. Its exact tree is
`cons(atom 4, atom 0)`, and all seven caller cells are retained.

## Explicit remaining scope

This is a mathematical signed-word procedure refinement, not an accepted
refinement of the original C compiler or the fixed 8086 bytes. `Fields` requires
a negative cons address for supported CAR/CDR accesses; malformed forms and
non-cons primitive arguments have no successful derivation. This supported
domain must be carried into the final machine theorem or paired with an error
specification. The selected C-style source sequencing is explicit; compiler
sequencing/lowering has not been verified.

Memory and arithmetic here are mathematical integers. Per-program sufficient
RAM, integer and stack conditions remain to be connected to the evaluator,
beyond the already checked GC conditions. The [resource layer](evaluator-resources.md)
now preserves atom bounds and derives finite trees from each output frontier;
a pre-call GC budget does not yet establish a whole-program budget.
Input/output events are object-level
observations: the model does not prove tokenization, interning, symbol strings,
character rendering, bestline or BIOS implementations. The fixed assembly
profile still needs its own NIL, COND, Pairlis and builtin-offset treatment.

Receipts and full axiom logs are saved for `word-memory-r1-v2`,
`word-procedures-r1-v2`, `word-basic-r1-v1`, `word-refinement-r1-v2`,
the exact example and integrated project audit. Milestone metadata retains
source/artifact hashes, a source bundle and immutable artifact copies.
