# Finite general PRINT forward refinement

`PrintArgumentsMachineForward.lean` proves execution from the actual PRINT159
entry for every finite argument-print derivation with its represented heap,
NUL-terminated names, stack budget and independent firmware environment.
The object170/list124 proof uses mutual induction over all five semantic
branches. Its recursive machine calls come from induction hypotheses.

The result preserves raw AX/DX, ordered teletype requests, the original
caller and stack, the complete heap, and the declared protected bytes.
PRINT159 exchanges SI/DI, so its returned DI is the original SI.

The 46 new modules and 138 axiom audits are sealed with clean remote host receipts.
The root has 133 imported modules, giving a 134-source closure. Run
`scripts/verify-rep-closure.py`, then `scripts/verify-print-mutual.py` to
check current sources, artifacts and receipt dependency contexts.

This is finite constructive forward refinement under explicit resources.
Universal correctness of all observed PRINT returns, full mutual evaluator
refinement, recursive GC and fixed-binary end-to-end verification remain open.
