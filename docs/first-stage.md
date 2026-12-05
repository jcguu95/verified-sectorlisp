# Sector Lisp verification: first-stage findings

Pinned upstream: https://github.com/jart/sectorlisp/tree/162c845c1dc3d0ac445951b6ef5af9f660682143
Every vendored source SHA-256 is in upstream-manifest.json. Sources retain their
upstream copyright and license notices. C probes include the unmodified lisp.c.

## Observed semantics

The C reference represents atoms as nonnegative offsets in the intern table;
cons cells are negative offsets into M, allocated in two-word units. EQ compares
those integer representations, including cons addresses. It is not structural
list equality. Apply extends the current environment rather than capturing a
lexical closure. Illegal arguments/unbound symbols and I/O need separate specs.

At Eval entry, A saves the allocation frontier. After evaluation, B is the
frontier. Gc traverses the result: pointers x < A are newly allocated cells and
are recursively copied; atoms and old cells are unchanged. Copying has no
forwarding table. Returned references are preadjusted by A-B, then the copying
buffer is moved back with the final loop. Later modules formalize source
preservation, overlapping moves, finite RAM, integer and parameterized frame
capacity; actual ABI/machine stack execution remains open.

The experiment gives:

- Shared NEW cell: before copying two paths have equal addresses; afterwards
  their contents agree but addresses differ.
- Shared OLD cell: addresses are preserved by this collection.
- Complete upstream Eval also produces the new-cell sharing change.
- A Lisp observer of the escaped result gets NIL; EQ X X within its creator
  gets T. This is an observation about implementation semantics, not a claim
  that the upstream implementation violates its intended dialect.

Actual constructed Lisp expressions (uppercase symbols, application syntax):

```
((LAMBDA (Y) (EQ (CAR Y) (CAR (CDR Y))))
 ((LAMBDA (X) (CONS X (CONS X (QUOTE NIL))))
  (CONS (QUOTE A) (QUOTE NIL))))
; NIL

((LAMBDA (X) (EQ X X)) (CONS (QUOTE A) (QUOTE NIL)))
; T
```

A is a synthetic interned-symbol identifier in the harness; no READ/PRINT path
is used. This avoids mixing parser/BIOS behavior into the GC experiment.
The Lisp expressions above are represented as heap ASTs and passed to the real
Eval function, not to a reimplemented interpreter.

## Lean model and precise theorem

SectorLisp/GC.lean defines atom/cell pointers, tree values, partial heaps,
inductive Represents, old-region closure, fresh writes and the Collect execution
relation. Its constructors describe operations, not their correctness.

`collect_preserves`: for arbitrary finite represented heaps (including DAGs),
if old cells only reference old objects, the initial destination agrees with the
source on old addresses, and Collect executes with fresh new allocations, the
result represents the same tree value. `collect_frame` preserves allocated
existing cells and every old-region address. `represents_unique` proves the
abstract tree value is unambiguous. `relocation_preserves` is a separate general
address-remapping lemma, conditional on preservation of heap edges.

SectorLisp/Copy.lean defines an executable fuel-bounded copier, proves that every
successful execution satisfies Collect, and derives tree preservation. A concrete
shared-DAG execution witnesses loss of address sharing, so the theorem is not
vacuous and does not accidentally assert cons identity preservation.

SectorLisp/Resources.lean adds `copy_complete`: if the fuel exceeds the represented
value's depth and every address at/above the allocation frontier is free, copying
succeeds, advances the frontier by at most the value's unfolded cons-cell count,
and leaves all addresses beyond the new frontier free. This is an unbounded-heap
model bound; it does not establish finite C RAM or machine stack safety.

## Scope and next obligations

This is a GC semantic prototype, not verification of upstream C or a binary.
The model uses upward-growing natural-number addresses and an immutable source;
the C implementation uses downward-growing negative word offsets and one RAM.
Source cells are retained in these initial modules. The later WordMove and
Staging modules model the actual predecrement epilogue and its physical layout;
the later RecursiveGC, RightGC and MixedGC modules establish the live recursive
Gc-to-layout correspondence. See gc-traces.md for the policy/resource extension.

An atom-EQ tree-language theorem could provide a separate restricted-domain
result. The active goal includes every supported EQ behavior and requires a
heap-aware semantics exposing allocation/collection, or a suitable explicitly
stated nondeterministic identity specification.
Do not claim context equivalence for unrestricted EQ from tree preservation.

Next: derive old-region closure from evaluator allocation history and immutability,
connect the evaluator with an address-sensitive Lisp semantics, then add the 8086 instruction
subset and fixed bytes. Original assembly uses 16-bit segments, wraparound, BIOS
contracts, and overlapping instruction/data regions. Its GC control flow also
needs a separate correspondence check; C correctness alone proves no binary claim.
