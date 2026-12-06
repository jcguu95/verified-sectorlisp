# Intel 8086 REP MOVSB source review

This review compares the shared architectural `State`, `movsbData`, and
`repMovsbData` with the 1979 Intel 8086 Family User's Manual, order 9800722-03.
It covers the data action proposed for the fixed image's `F3 A4` pairs at
219 (Intern) and 463 (GC). Core decoder/executor integration remains pending
at the bound source snapshot. This is a source/specification review, not a
Lean proof of the physical processor or of the entire binary.

The reference PDF and extracted text are retained under
`.lake/references/intel8086`. PDF pages 63, 65, 84, 264, and 271 were rendered
and visually inspected. Their SHA-256 hashes and the exact Git source snapshot
are recorded in `evidence/intel-8086-rep-review.json`.

| Manual requirement | Shared-state data action | Evidence |
| --- | --- | --- |
| Source string defaults to DS; destination string uses ES | Reads `physical DS SI`, writes `physical ES DI` | PDF 63, printed 2-40 |
| Each MOVSB transfers one byte before adjusting both indices | `storeByte` of the current source byte, then SI/DI updates | PDF 65, printed 2-42; PDF 271, A4 opcode row |
| DF=0 increments; DF=1 decrements; byte index delta is one | `movsbData` chooses Word delta 1 or -1 | PDF 65, printed 2-42 |
| REP starts with CX repetitions; CX=0 skips the string operation | `repMovsbData` uses the input CX's natural value; zero iterations return the input state | PDF 65, printed 2-42 |
| CX is decremented after each element | `repMovsbLoop` decrements CX after each `movsbData` action | PDF 65, printed 2-42 |
| REP MOVS continues while CX is nonzero; ZF does not control MOVS repetition | The loop depends only on its CX-derived count | PDF 65, printed 2-42 |
| MOVS and the repeat prefix do not change flags | Data actions retain all flags | PDF 65 and 84; printed 2-42 and 2-61 |
| REP prefix encoding is 1111001z; MOVSB is A4 | Proposed decoder accepts F3 A4, length two | PDF 264, printed 4-25; PDF 271, printed 4-32 |

The manual explicitly permits interrupts between string elements. The complete
REP data action is therefore a model of uninterrupted execution. It must not
be presented as covering arbitrary interrupt-handler interleavings. The current
model also treats memory as ordinary total RAM. Device-memory effects and
external writes need environment transitions before they can be included.
The proposed Core form covers only the fixed two-byte F3 A4 instruction;
combined prefixes and segment overrides are outside this subset.

The forward snapshot lemmas impose DF=0, destination at or below source, and
explicit bounds excluding offset and physical-bus wrap. The primitive MOVSB
data action supports both direction values and retains the architectural
16-bit offset arithmetic. Those bounds concern the copy correctness theorem,
not a redefinition of MOVSB.

`scripts/verify-intel-8086-rep-review.py` checks retained reference hashes,
source hashes at the recorded commit, and both binary byte pairs. It does not
run Lean or turn this review into a hardware-correctness proof.
