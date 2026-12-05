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
Peak depth is at most represented tree depth plus one. This theorem quantifies
over finite execution derivations. `GcPolicy.lean` additionally proves every
policy-selected execution succeeds when fuel exceeds tree depth. A policy may
inspect the unfolded path, current memory, counter and source pointer. Constant
policies correspond to the two existing fixed-order executable collectors.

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

`GcInt32.lean` adds the explicit `AtomsFit32` premise: each represented atom
code is at most 2147483647. From this bound and temporary allocation capacity,
`gc_int32_checked` derives a recursive `CheckedGcRun` certificate for the exact
operational execution. Every call's threshold, offset, counter and pointer;
each cdr address; each Cons operand, predecrement and adjusted return pointer;
and every event address and loaded/stored value fit signed 32-bit int.
The certificate erases to `GcRun` and has no tree-preservation premise.
Atom code bounds alone do not certify the symbol table or printer reads.

`GcFinite.lean` combines successful policy execution, that arithmetic certificate,
RAM access bounds, the parameterized frame budget and the post-move tree result
in `policy_gc_finite`. Its premises are initial representation/layout, old-region
closure, a fresh frontier, ordered marks, depth fuel, unfolded allocation capacity,
atom bounds and an explicit per-frame byte budget. The arithmetic model is for
32-bit C int; the binary's actual 16-bit state remains a separate obligation.

## Mixed witness

`MixedExample.lean` uses car-first at the root and second leaf, and cdr-first
at the first leaf and tail. Its sixteen events form an actual mixed execution
on the original shared-DAG memory. The result ends at scratch cx=-14, returns
adjusted root -8 and compacts with overlapping source/destination. The tree and
RAM theorems are instantiated on that same operational trace. `GcFinite.lean`
adds the corresponding executable alternating-depth policy and the integer
certificate/value bound on all sixteen events of that trace.

Compiled C, symbol-table validity, the evaluator and 8086 refinement remain open.
Tree equality does not assert unrestricted cons-identity EQ preservation.
