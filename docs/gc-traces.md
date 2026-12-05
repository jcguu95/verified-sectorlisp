# Mixed-order live-word execution and resources

`GcTrace.lean` defines `GcRun`. Each copied node can use either recursive
argument order independently. Its constructors contain the actual comparison,
recursive calls on live-memory field values and the two `Cons` stores. They do
not contain any tree-preservation premise. A chronological `Access` list records
the address and value of each load/store; `peak` records recursive-frame depth.
Both earlier executable fixed-order collectors embed into this relation.

## Semantic refinement

`MixedGC.lean` proves `mixed_gc_refines` for every finite `GcRun` beginning with
a represented source tree and the stated source/staging/heap invariant. It
constructs a shadow result heap, proves source words unchanged, establishes the
staged layout, extends the initial heap, and bounds new allocations by unfolded
tree cell count. Its output pointer is confined to old or copied cells, and its
tree representation agrees with the input.

`mixed_gc_then_move` starts with the original physical source and a fresh frontier;
it derives the output layout and region rather than assuming them. The subsequent
overlap-safe epilogue yields the original tree at the returned adjusted root.
Peak depth is at most represented tree depth plus one. This is universal over
finite execution derivations; it is not yet a totality theorem for every possible
order-selection policy. Policy totality remains a separate obligation.

## Finite resources

`GcBounds.lean` proves every recorded GC event address lies between the final
allocation frontier and zero. If `base + unfolded tree cells <= 8192`, all loads
and stores lie in the C array's M-relative interval `[-16384, 16384)`.
The existing epilogue access theorem covers the subsequent move.

The recursive-depth bound provides a finite frame budget. Copied nodes have
peak at least two, so a nonrecursive Car/Cdr/Cons primitive call fits under that
bound in this call model. `gc_run_stack_bytes` uses an explicit maximum per-frame
byte size and proves that the resulting budget suffices. Neither actual C ABI
frame sizes nor machine stack stores are certified by that parameterized theorem.
Those must be related to a compiler or to the actual 8086 instruction trace.

RAM addresses do not establish that every stored value or every arithmetic
operand fits C int. Arbitrarily large natural-number atom codes are still
permitted by the semantic representation. A bound on those codes, per-event
value checks and arithmetic/return-pointer checks remain to be proved.

## Mixed witness

`MixedExample.lean` uses car-first at the root and second leaf, and cdr-first
at the first leaf and tail. Its sixteen events form an actual mixed execution
on the original shared-DAG memory. The result ends at scratch cx=-14, returns
adjusted root -8 and compacts with overlapping source/destination. The tree and
RAM theorems are instantiated on that same operational trace.

Compiled C, symbol-table validity, the evaluator and 8086 refinement remain open.
Tree equality does not assert unrestricted cons-identity EQ preservation.
