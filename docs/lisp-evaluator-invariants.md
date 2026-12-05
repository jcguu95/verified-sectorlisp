# Heap-aware Lisp evaluator invariants

The checked language model uses atom/cell pointers and a dynamically scoped
association-list environment. EQ compares pointer identity. Finite `Value`
trees are a separate observation; the checked shared-DAG example changes EQ
after copying while preserving the tree.

`LogicalGc` records actual recursive copying operations in either order.
`word_gc_heapCollect` maps a live signed-word GC trace to the logical collection
boundary. `heapCollect_valid` independently derives heap validity, a live root
and preservation below the saved mark from these logical operations.

The mutually generated recursors prove `eval_valid`, `evlis_valid`,
`evcon_valid` and `apply_valid`. Every successful finite derivation, starting
with a dense chronological heap and live inputs, returns a valid heap and live
result. It also preserves every cell below the caller's entry frontier.
`eval_result_represents` then derives a finite tree for the result. BuildTree,
Assoc and both Pairlis allocation orders have their own checked lemmas.

This is partial correctness of the heap-aware operational language model.
It does not prove that every Lisp program terminates or that the C/8086
evaluator implements these rules. Full evaluator word correspondence,
per-program finite resource conditions and actual stack accesses remain open.
READ/PRINT events are abstract object observations; tokenization, symbol table,
character rendering and BIOS behavior remain separate obligations. C symbol
offsets are explicit in `cBuiltins`; assembly has a separate pending profile.

Successful jobs: `logical-gc-r1-v1`, `lisp-semantics-r1-v2`,
`lisp-basic-r1-v1`, `logical-properties-r1-v2`, `eval-invariant-r1-v3`,
and integrated `lisp-eval-audit-r1-v1`. Receipts, full logs, source/artifact
hashes and declaration dependencies are saved in `evidence/`. The milestone
archive preserves all six artifacts and a Git source bundle. Failed attempts
are retained as development evidence and excluded from accepted verification.
