# Evaluator heap and collector boundaries

This milestone supplies the heap invariants required to compose evaluator
operations and GC calls. It does not yet prove the evaluator or a compiler.
The new modules are pending remote host checks until successful receipts are accepted.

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

Dynamic environment extension, primitive dispatch, symbol-table validity, READ
and PRINT contracts, the C sequencing bridge and the actual 8086 register/stack/
BIOS execution remain open. The language boundary must cover supported cons EQ
behavior; an atom-only tree language would be a separate restricted theorem.
