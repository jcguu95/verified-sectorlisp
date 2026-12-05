# Recursive signed-word collector milestone

`RecursiveGC.lean` models the pinned upstream C `Gc` and `Cons` expressions
using signed word addresses. `wordGc` tests `x < frontier mark`, reads car from
the live memory, recursively evaluates it, then reads cdr from the resulting
memory and recursively evaluates that. `wordCons` writes cdr at `--cx`, then
car at `--cx`, and returns the allocation address plus `A-B`. The chosen
recursive argument order is car before cdr. The subsequent
[two-order milestone](gc-orders.md) supplies a cdr-before-car model as well.

## Established bridge

`CopyRegion.lean` proves that every successful abstract copying run preserves
closure of the old/scratch region and returns a reference inside it. Together
with tree preservation, `copy_region_represents` derives the `RegionRep`
previously assumed by the physical staging theorem.

`SourceBound` requires allocated source cells to lie below the initial scratch
frontier. `SourceLayout` encodes their original, unadjusted car/cdr pointers in
word memory. Fresh two-word writes preserve those source words, including when
the next cdr read occurs after a recursive car call. `wordGc_refines` matches
every successful abstract copy execution and establishes `StagedLayout` from
the actual stores. New fields already hold pointers to the eventual compacted
layout, while the returned root is also preadjusted.

`collector_then_move` combines these results with the overlap-safe epilogue.
Its initial assumptions are a valid source-word encoding, bounded source
allocations, old-region closure, `mark <= base`, a represented finite tree and
a successful executable copy run. Neither final-region representation nor
final staging layout is assumed.

`wordGc_complete_preserves` removes the success premise. A fresh source frontier
and fuel greater than represented tree depth guarantee a result, a final
allocation frontier at most `base + unfolded tree cells`, and the same tree
after compaction. The existing RAM theorem applies if this scratch frontier
does not exceed 8192 cells. This does not yet certify every C stack operation
or every integer operand, including arbitrary atom identifiers.

`RecursiveExample.lean` begins with the physical encoding of the three-cell
shared DAG. Live recursion produces four scratch cells, changes `cx` from -6
to -14 and returns root -8. The eight-word move from [-14,-6) to [-8,0) overlaps.
`shared_recursive_then_move` proves the final tree from this original source,
rather than supplying a hand-assumed scratch layout.

## Remaining boundary

This is a mathematical model of the C expressions with one explicit argument
order. It has not been produced by a verified C parser/compiler, and it does
not by itself cover arbitrary recursive orders or actual machine stacks,
symbol-table validity, the full evaluator, or 8086 execution. The fixed cdr-first
policy is covered by the [two-order milestone](gc-orders.md); every finite mixed
execution and its RAM accesses are covered by the [trace milestone](gc-traces.md).
The trace milestone now also includes arbitrary-policy totality and explicit
per-frame/per-event integer certificates. Remaining machine-refinement
obligations are in [the plan](plan.md). Cons sharing and pointer-sensitive EQ
remain outside the tree equivalence proved here; the earlier counterexample
still applies.

All accepted Lean checks run on remote host. Successful receipts bind source hashes,
toolchain and artifact hashes. Failed development jobs are retained as failed
evidence and are excluded from the accepted verification report.
