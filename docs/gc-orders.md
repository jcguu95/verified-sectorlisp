# Two fixed recursive argument orders

The pinned C expression calls `Cons(Gc(Car(x),...), Gc(Cdr(x),...))`.
The C source does not specify which recursive argument is evaluated first.
The car-first live-word model is checked in `RecursiveGC.lean`; `RightGC.lean`
adds the cdr-first model. Both read the second source field after the first
recursive call has returned and use the same two predecrement `Cons` writes.

## Cdr-first refinement

`Mirror.lean` exchanges car/cdr fields throughout an abstract heap and mirrors
the represented tree. It proves that both transformations are involutions,
preserve old-region closure/freshness, and preserve tree depth and cell count.
The existing copier on this mirrored source visits the original cdr first.
Mirroring its destination heap back restores the original meaning of car/cdr.

`wordGcRight_refines` connects that executable abstract run to live-word
cdr-first recursion on the original physical source. The actual collector
stores the original car result in the car word and original cdr result in the
cdr word. It preserves source words and establishes the adjusted scratch layout.

`wordGcRight_complete_preserves` proves success from sufficient depth fuel and
a fresh frontier, bounds allocations by the same unfolded tree size, and gives
the same original tree after compaction. No output layout or region invariant
is assumed in this end-to-end theorem.

## Concrete comparison

`RightExample.lean` runs the original three-cell shared DAG. Both fixed orders
allocate four copied cells, finish at scratch cx=-14, and return final root -8.
Both eight-word epilogues overlap source/destination and represent `sharedValue`.
The root car word is -2 for car-first copying and -6 for cdr-first copying.
Thus physical layouts differ while represented tree contents agree. This
comparison by itself does not establish a difference in a Lisp EQ context.
The earlier shared-alias counterexample remains the evidence that GC does not
preserve unrestricted cons identity.

## Open obligations

These theorems cover two fixed policies: every recursive node uses car-first,
or every recursive node uses cdr-first. The subsequent
[mixed-order trace milestone](gc-traces.md) permits independent orders at each
node and proves finite-run preservation, per-access RAM bounds and a parameterized
frame budget. Its subsequent policy/resource extension proves arbitrary-policy
totality and integer values/operands under explicit atom bounds. Actual ABI
stack lowering remains open. Compiled C, symbols, the evaluator and the pinned
8086 binary remain unverified.
