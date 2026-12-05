# Evaluator heap and collector boundaries

This milestone supplies the heap invariants required to compose evaluator
operations and GC calls. It does not yet prove the evaluator or a compiler.
All four modules and the integrated project audit passed on remote host. Accepted jobs
are `eval-heap-r1-v4`, `heap-compact-r1-v1`, `gc-boundary-r1-v1`,
`gc-boundary-example-r1-v2` and `eval-heap-audit-r1-v1`. Source-bound artifacts,
hashes and the complete axiom list are retained in `evidence/`.
The five artifacts and a genuine source-history Git bundle are also archived in
`.lake/checkpoints/eval-heap/`; `eval-heap-artifact-archive.json` binds their hashes.

`EvalHeap.lean` defines an immutable allocation invariant: every cell points
only to earlier allocated cells, every index before the frontier is allocated,
and every index at or above the frontier is free. Sharing is permitted. A strong
induction derives a finite represented tree for every live pointer. Old-region
closure follows for every saved mark. A fresh evaluator Cons preserves that
invariant, all existing identities, the source-word encoding and representation.

`HeapCompact.lean` defines the complete logical heap after compaction. Old
indices stay unchanged, evaluation garbage is discarded, and the copied suffix
is relocated to the saved mark. Its new frontier is `mark + copied count`.
The module proves this heap agrees with every field of the actual overlapping
word move, has a dense allocated prefix and fresh suffix, preserves chronological
edges, and represents the copied tree at the adjusted result pointer.

`GcBoundary.lean` strengthens the live-word mixed-order collector summary with
the whole-heap invariant. Each final Cons uses children allocated earlier than
itself. The post-move theorem constructs the next complete source heap rather
than assuming its layout or closure. Every caller root older than the saved mark
retains its address and represented value. `policy_gc_restores` combines this
result with policy totality and explicit RAM/int32/frame-budget conditions.

A future evaluator proof must maintain that caller expressions, environments
and temporary roots are older than each nested call's saved mark. Unrestricted
cons EQ remains pointer equality; preserving the represented tree of a copied
new result does not assert preservation of sharing.

`GcBoundaryExample.lean` instantiates this result on the exact sixteen-event
mixed-order shared DAG. It derives the complete four-cell heap from the real
moved words, including distinct addresses for the formerly shared leaves. A
subsequent evaluator Cons uses the recovered frontier and preserves the escaped
result's address and tree representation.

Dynamic environment extension, primitive dispatch, symbol-table validity, READ
and PRINT contracts, the C sequencing bridge and the actual 8086 register/stack/
BIOS execution remain open. The language boundary must cover supported cons EQ
behavior; an atom-only tree language would be a separate restricted theorem.
