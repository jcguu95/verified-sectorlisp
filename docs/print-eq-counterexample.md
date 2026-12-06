# Initialized PRINT result discrepancy

The retained logical C-style PRINT rule returns NIL. The fixed 8086 image has a verified initialized execution of `(PRINT (QUOTE EQ))` that returns AX `0x0E00` after 112 actual instructions. Logical-result uniqueness under the concrete builtin profile proves that no logical Eval result can match this machine word. A separate 43-instruction Apply fixture establishes the same discrepancy at the primitive procedure boundary.

These fixtures load the pinned image, an ordered argument/expression heap, and actual caller return words into explicit RAM. INT10 points to `0000:0400`, which contains IRET. The traces execute the actual interrupt stores, IRET reads, PRINT instructions and return GC; no callee result is assumed. The full Eval fixture preserves the original 16 heap bytes and returns to IP80 with SP2050, CX32784 and DX0. E/Q teletype requests have service witnesses at the two actual handler entries.

This is an initialized architecture-model counterexample. It does not establish boot/reader reachability, physical BIOS compatibility, physical rendering, or general evaluator correctness. The retained logical NIL rule remains unchanged. An assembly specification must handle the actual PRINT result convention before a general refinement theorem can be proved.

Eight verified modules provide 42 declaration audits. `evidence/print-eq-counterexample-verification.json` binds the exact clean sources, receipts, logs, import closures and immutable artifacts. Refresh the full provenance audit before running `scripts/verify-print-eq-counterexample.py`.
