# Actual finite Pairlis execution

The fixed 8086 procedure at offset 344 implements the original assembly Pairlis relation. A finite semantic derivation determines its actual instruction budget: 25 times the binding rounds, plus the final two-instruction TEST/JZ dispatch. Both Cons allocations arise from real instructions and stores. The final heap, environment pointer and allocation order remain exact.

Every architectural trace of that budget satisfies the same complete semantic and caller contract, including independent admitted AF choices for each TEST. The final continuation is 404; Pairlis itself does not execute RET. Original SP, bounded caller words, segments, BX, DF/IF/TF, atomic view, raw BP and BIOS world are preserved. The actual byte footprint is the shared four-byte stack interval and the allocated heap interval; represented names and NUL bytes outside it remain intact.

The theorem requires input evaluator-memory representation, encoded input registers, an environment pointer bound, fixed runtime code, BX 2, boot CS/SS, DF false, SP at least 516 with its next byte below 32768, and atomic fields below SP - 4. Final semantic capacity below 8192 derives the source allocation space. Name preservation separately requires a represented table ending at or below SP - 4.

Thirteen verified modules supply 76 declaration audits. The report in `evidence/pairlis-machine-verification.json` binds current source hashes, clean receipts, logs and immutable artifacts to the full provenance audit. Run `scripts/verify-rep-closure.py` before `scripts/verify-pairlis-machine.py` when refreshing it. Complete evaluator execution, concrete READ/PRINT, BIOS firmware, boot reachability and hardware correctness remain open.
