# Traced word evaluator operations

`AccessHelpers` and `AccessRun` carry chronological heap read/write traces
through all eighteen finite word evaluator rules. Erasure preserves the original
meter, exact endpoints and object I/O observation. Coverage instruments every
metered derivation without selecting another allocation charge. It retains both
Pairlis orders and each GC derivation's independent recursive order choices.

The `Fields` operation records two word reads in the existing procedure model.
The C or 8086 instruction refinement must relate the instructions actually used
by each primitive to an appropriate operation trace; this is not a claim that
all native CAR/CDR helpers issue these same two instructions. Evlis retains the
second Fields operation after evaluating the head, with the then-current memory.
Cons stores retain exact addresses and values. A traced collector includes its
own GC trace and the actual descending, possibly overlapping move trace.

Object PRINT now carries a finite read-tree traversal. It erases to the existing
CRepresents observation, while coverage constructs it from that observation.
This makes heap reads explicit; it does not implement symbol-string printing,
character emission, bestline or BIOS. Exact raw pointer EQ is unchanged and must
not be inferred from equal unfolded trees.

`AccessChecks` derives checked addresses and values for each supplied Assoc,
read-tree and collector trace from input layout, validity, live roots, atom
bounds and initial capacity. Collector safety uses the actual supplied GC/move
traces rather than an existential alternative with the same output. Scratch
value bounds follow from the collector operations and heap invariants.

`AccessAllocChecks` checks every object BuildTree store and both Pairlis traces
under one cumulative allocation budget. Intermediate heaps, atom bounds, caller
lifetime and remaining capacity are derived from semantic invariants and the
recorded prefix charge. It supplies no intermediate safety premise.

The next theorem must combine these helper checks with all eighteen Run cases,
derive caller/child atom and liveness facts and propagate their residual budgets.
The presence of a trace alone does not prove the complete evaluator trace safe.
All scalar comparison operands and physical recursion frames also need their
own complete certificate. Symbol/character I/O, compiler/ABI, fixed 16-bit binary,
segment/flag/boot and BIOS contracts remain open. The C word RAM and 32-bit
integer bounds are not substitutes for the machine proof.

## Checkpoint at goal change

All four source modules passed on remote host. `access-alloc-checks-r1-v2` is saved
with its successful receipt and verified downloaded artifact. The planned
`access-traces-audit-r1-v1` aggregate check and artifact archive were not
executed before the user paused and replaced the goal. They are not accepted
evidence. Further work follows the fixed-machine plan.
