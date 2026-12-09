# Original scoped correctness certificate

The original scoped correctness objective is **formally SEALED and independently verified**: **18/18 resource constructors, all eight original admitted Eval/Evlis/Evcon/Apply goals, four CarFirst semantic refinements, fixed-image procedure-entry wrappers, and the original full GC caller pair**.

The [final Lean source](../SectorLisp/X86/AdmittedCompleteOriginalKernelCheck.lean) was compiled on remote host as `slisp-complete-original-r675-v1`, finishing at **16:41:51 UTC−6 on 2026-12-09**. Its exact closure contains **798 verified imports and 25 standard axiom audits**. Independent root review verified all **799 sources including the final module**, matching the source, artifact, receipt, log and imported evidence. The fixed `machine/sectorlisp.bin` has 512 bytes and SHA-256 `0d6ad163e77e89de7d0cc2eaa95136545bb28724165c60f71305a81335ead953`; it matches the Lean literal image. The executable region is the immutable first 471 bytes.

The theorem retains the original finite resource budgets, valid procedure-entry representation and loaded code, recursive invariant, initial Compatible/transport, independent keyboard and teletype availability, and original GC caller conditions. It proves refinement against the repository's used 8086 execution model and existing AssemblyLisp.CarFirst semantics with actual I/O effects. It does not claim boot/REPL correctness, physical BIOS or independent hardware ISA certification, termination of arbitrary unbudgeted inputs, or older PRINT-NIL equivalence.

The required [current used-instruction architectural source review](current-used8086-source-review.md) is also complete, with no concrete mismatch found against the retained Intel 1979 manual. This source review remains distinct from the Lean certificate and independent hardware certification.

Evidence:

- [Exact formal receipt](../evidence/slisp-complete-original-r675-v1-receipt.json) and [closure archive](../evidence/slisp-complete-original-r675-v1-archive.json).
- [Independent full root review](../.lake/drafts/sectorlisp-complete-original1454-sealed798imports-full-goal25-root-independent-r1939.json).
- [Current eighteen-case ledger](../.lake/drafts/original-resource-frontier18-r680.json) and [machine-readable certificate](../evidence/original-goal-certificate.json).

Main remains **83/118**, the historical pending-module frontier; it is not a percentage of this completed scoped objective.
