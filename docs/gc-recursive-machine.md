# Recursive fixed-image GC proof sources

The complete recursive copier and collection proof sources are integrated for remote host kernel checking. Their source integration is recorded in `evidence/gc-recursive-source-integration.json`; that record is a source/import audit, not a successful Lean receipt.

`GcRecursiveMachine.gc_machine_copy_refines` uses fuel induction over the deterministic car-first logical copier. Each branch composes the actual five-instruction car-call prefix, a recursively derived child execution, the three-instruction cdr-call prefix, a second child execution, and the eleven-instruction allocation/return suffix. It derives all thirteen `GcPost` fields, including exact heap/root identity, caller return, register/segment/direction preservation, and the complement of both stack and scratch write intervals. Child machine results are induction conclusions.

`gc_machine_value_refines` derives copier existence and intermediate capacity from a finite represented value and explicit stack/heap budgets. `GcCollection` composes the actual four-instruction call prelude, recursive body, and eight-instruction compaction tail. Its valid-heap theorem returns the exact logical collection result, compacted `MachineHeap` and heap invariant, mapped root with pointer bound and Lisp meaning, retained-cell agreement, caller IP/environment word/SP, complete byte frame, segments/direction and unaffected registers.

`GcEnvironmentBoundary` separately proves the retained environment pointer keeps its identity and Lisp meaning under explicit old-pointer closure. `SymbolRep` and `GcSymbolBoundary` derive name and terminator preservation from the complete collection byte frame, including writable symbol bytes above image offset 512.

Successful receipt-bound checks and immutable artifacts are required before any of these new sources are reported as verified. Even after the GC chain passes, the complete evaluator, BIOS environment, boot entry contract and full fixed-binary theorem remain separate obligations; the overall goal remains active.
