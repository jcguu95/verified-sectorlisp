# Current used 8086 architectural source review

The current used instruction subset has completed source-to-manual review. The reviewers found no concrete semantic mismatch in the examined encodings, data actions and defined flags. This complements the separately sealed Lean program proof; it is not hardware certification or a proof of every 8086 instruction.

The retained reference is *The 8086 Family User’s Manual*, October 1979, order 9800722-03, SHA-256 `717194ec03520d6499a40523abdfd4ed15a2b8ccc45a21c653e2b443c248664c`.

- [Strings, INT/IRET and FLAGS review](../evidence/sectorlisp-current-used8086-strings-INT-IRET-source-authority-review-readable-r1899a.md), completed at 17:02:54 UTC−6 on 2026-12-09: sixteen full visual pages, current source hashes and actual fixed-image instruction bytes.
- [TEST/XOR, undefined AF, INC/DEC and byte data/ALU review](../evidence/sectorlisp-current-used8086-TEST-XOR-AF-INC-DEC-ByteAlu-ByteData-Intel1979-exact-source-ten-actual-visual-pages-independent-review-r1859b.json), recorded at 17:02:11 UTC−6: ten full visual pages and exact current source hashes.
- [Durable evidence manifest](../evidence/current-used8086-source-review-manifest.json): both original reports, retained manual hashes, checked source hashes and copied visual-page hashes.
- [Independent root review](../evidence/sectorlisp-current-used8086-final-source-manual-visual-independent-root-audit-r1941.json), recorded at 17:07:21 UTC−6: 45 exact source/manual/page checks passed, with direct INT page inspection.
- Earlier [Cons/GC instruction review](intel-8086-cons-gc-review.md) and [REP MOVSB review](intel-8086-rep-review.md) remain unchanged. The current review verifies their connection to the current definitions.

Undefined logical AF remains an arbitrary per-step choice. Reserved FLAGS bits remain indeterminate. String execution is modeled atomically over ordinary RAM; asynchronous interrupt interleavings, bus/prefetch/device timing, physical BIOS, reset/boot and unreviewed opcode variants are outside this review. No proof, model, hypothesis or historical evidence was changed.
