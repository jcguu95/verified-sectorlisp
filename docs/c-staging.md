# C GC epilogue and staging-layout milestone

Pinned source: upstream/lisp.c at commit
162c845c1dc3d0ac445951b6ef5af9f660682143, Eval's final block:

```c
B = cx;
e = Gc(e, A, A - B);
C = cx;
while (C < B)
  M[--A] = M[--B];
cx = A;
return e;
```

## Representation and the overlap issue

Abstract cons index a has C pointer -2(a+1). An allocation frontier of n cells is
-2n. Thus x < A corresponds exactly to a >= mark. If evaluation ends at base
cells and copied cell i is allocated in scratch at index base+i, then its pointer
is adjusted by A-B = 2(base-mark), yielding final cell index mark+i.
Scratch fields already contain these final pointers before the move; they are
not raw pointers requiring a later pointer-rewrite pass.

The C probe constructs a five-cell shared DAG that unfolds into 31 copied cells.
Its 62-word destination overlaps the scratch source, yet every final word matches
the initial source snapshot. The required condition is B <= A and the specific
predecrement copy direction, not disjoint source/target ranges.

## Checked definitions and theorems

WordMove.lean models each C loop iteration with signed word indices and a memory
store. `move_word` proves per-word equality with the initial source snapshot for
arbitrary lengths, including overlap. `move_frame` preserves all words outside
the destination. `move_snapshot` gives the whole final memory equation.
`move_frontiers` gives the final A/B counters, and `move_loop` relates the
counted implementation to the operational while-loop with its C < B guard.
`move_access_bounds` proves that every load and store is within a specified
finite RAM interval.

Staging.lean connects cons indices to negative C pointers. `new_cell_test` and
`preadjust_pointer` establish the comparison/offset equations. `RegionRep`
restricts a result to old cells and copied scratch cells; discarded evaluation
cells are excluded. `StagedLayout` describes physical car/cdr words containing
adjusted pointers. `staging_preserves` proves that the actual modeled move
produces a C-readable tree with the same abstract value.

The C RAM declaration uses octal 0100000 = 32768 int words, and M points to its
middle, so relative indices are [-16384, 16384). `staging_ram_bounds` uses the
explicit sufficient condition base+count <= 8192 cons cells. Scratch capacity
must include the original allocations plus the expanded result. The corresponding
arithmetic operands and adjusted pointers fit 32-bit signed C int, proved in
`staging_int32_safe`. This is a 32-bit-int C model, distinct from the 8086 binary's
16-bit registers and word memory.

StagingExample.lean supplies a concrete old-free shared-DAG witness: copied cells
3 through 6 occupy scratch words [-14,-6), moving to [-8,0). The intervals
overlap. `shared_after_physical_move` proves the final C-readable root at -8
represents the expected tree. Atom identifiers in this witness are abstract codes;
symbol-table validity and reader/printer behavior are separate obligations.

## Precise remaining gap

No compiled C or 8086 binary has been verified. The subsequent
[recursive collector milestone](recursive-gc.md) establishes StagedLayout and
RegionRep from an initial valid source heap for a live-word model that evaluates
car before cdr. Source preservation and allocation order are proved there.
The [two-order milestone](gc-orders.md) also checks a fixed cdr-first policy.
The [mixed-order trace milestone](gc-traces.md) checks every finite mixed-order
run, its RAM accesses and a parameterized frame budget. Policy totality,
integer values/operands, full C semantics and actual machine stack execution
remain open. The epilogue theorem itself still states its
layout/representation conditions explicitly.

## Interactive proof development

The move_snapshot proof was developed through a persistent remote Lean server.
The first driver successfully exposed an intermediate proof goal but failed when
it read a partially uploaded JSON command. The corrected driver requires a fresh
run name and command publication by uploading .pending, then atomically renaming
it to .json. It observes goal states, document versions and diagnostics through
one server process, then shuts it down. A final batch Lean check independently
checks the saved source. Evidence includes both failed and successful jobs.

Use scripts/lean_lsp_session.py SOURCE.lean LINE COLUMN FRESH_RUN_NAME in an remote host
Python compute job. Publish only the next numbered command into the command
folder reported in the initial snapshot. Do not upload directly to a watched
.json filename. Existing commands are rejected, not replayed. Send a finish
command and collect the receipt; command waiting is bounded to ten minutes.
