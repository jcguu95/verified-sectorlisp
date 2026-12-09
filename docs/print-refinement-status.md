# PRINT refinement status

This status records the current proof boundary. The goal remains refinement of the fixed binary, GC and the complete evaluator, including PRINT and READ. Main verification is **68 / 118**. Source drafts, isolated proof modules and successful local source checks do not increase that count.

## Semantic target and the sealed counterexample

The project explicitly separates the retained C-style `SectorLisp.Lisp` semantics from the fixed assembly profile; see [assembly semantic profile](assembly-semantic-profile.md) and [evaluator design](evaluator-semantics-design.md). Retained `Lisp.Eval` forces PRINT to return NIL. The assembly profile retains the actual primitive result rather than silently importing that rule.

The SEALED `EvalPrintEqLogicalMismatch` v2 evidence establishes an initialized 112-step execution of `(PRINT (QUOTE EQ))` whose AX differs from the retained logical NIL result. Its [archive](../evidence/machine-rep-closure-x86-evalprinteqlogicalmismatch-r1-v2-archive.json) records 57 imports and five standard-axiom audits. The [counterexample description](print-eq-counterexample.md) explains the identity BIOS handler and the exact trace. This does not prove boot or Reader reachability, physical BIOS behavior, or general evaluator correctness.

That fixture uses IVT bytes `[0, 4, 0, 0]`, pointing to `0000:0400` containing IRET. The current [PrintCompatible definition](../SectorLisp/X86/ContextualFirmwareKernelCheck.lean) requires IVT bytes `[0, 0, 0, 32]` and IRET at address 131072. By direct source-byte comparison, the old fixture does not satisfy this particular compatibility condition. It therefore cannot be presented as a counterexample to the current contextual theorem. No new Lean comparison proof was run for this status.

The fixture proves code loading, heap representation and an ordered finite input tree. Its current contextual resource membership remains unestablished: the full runtime symbol/spare representation, stack room, recursive invariant, semantic PRINT stack certificate and SAME admitted trace still require explicit proofs or comparison. The sealed counterexample alone supplies none of these additional certificates.

Current [AssemblyConcrete semantics](../SectorLisp/AssemblyConcreteEval.lean) and contextual goals retain the raw result, subsequent GC root, full posts, events and world. Event equivalence alone is insufficient. There is no established blanket equivalence to retained `Lisp.Eval`, and this status does not change either semantics or the requested goal.

## Persistent source draft and verified progress

The reviewed PRINT159 draft is saved locally as [PRINT159-r1365.lean](../.lake/drafts/PRINT159-r1365.lean), with a [hash and status ledger](../.lake/drafts/PRINT159-r1365.json). It has 3417 lines and SHA-256 `ce4f335029247be5c8a73a57bdfef2dd2d4b74708df4e3488275ba696efe6255`. The copy was checked byte for byte. Its status is **SOURCE_ONLY_UNCOMPILED_NOT_SUBMITTED**; source review is not remote host verification.

These files are persistent local drafts under the existing ignored `.lake/` directory. They are not formal imports, compiler cache artifacts, Main entries or source-pin entries. The links describe local workspace files, not an installed Lean dependency.

GC tail preparation was committed as `191b27c`: [AdmittedEvalGcTailKernelCheck](../SectorLisp/X86/AdmittedEvalGcTailKernelCheck.lean), 396 lines, SHA-256 `dcadd4ec8a4f3719971518cfffdd49a7af76edc5885aab95fdd7109de5deac5a`. It remains **SOURCE_ONLY_NOT_SUBMITTED**, depends on the SEALED outer GC module, and does not depend on the failed 66-line collection-return job. The failed job and its status remain preserved pending diagnostic retrieval.

## ApplyPRINT source connection under review

The new [four-provider composition](../.lake/drafts/ApplyPRINT-composition-r1372.lean) combines the preserved PRINT159 body with three small leaves: [the actual eight-CPU Apply334 entry prefix](../.lake/drafts/ApplyPRINT334-r1368.lean), [the public machine execution leaf](../.lake/drafts/ApplyPRINT-execution-r1370b.lean), and [the runtime-spare/uniform original FirstReturn goal leaf](../.lake/drafts/ApplyPRINT-uniform-r1371.lean). The combined source has 3744 lines and 63 audit requests, SHA-256 `d83dfdbb02516008fa7d220b5ecbc8072fb888dc446685881119a1ff978ff3e3`.

The supplied [composition ledger](../.lake/drafts/ApplyPRINT-composition-review-r1373.json) records six source composition checks with no errors: the original bodies remain byte-exact and imports are combined without fictional draft dependencies. This is not a completed proof check. The eight-CPU prefix has a reported A review of 18 source checks; the original 116-line uniform-goal leaf has completed A22/B27 source checks with no errors; the corrected incremental reports preserve its source and label the uniform tuple correctly. The execution leaf now has a completed [independent Root source review](../.lake/drafts/ApplyPRINT-G2-review-r1377.json): 14 checks, no errors, covering the original hypotheses, eight-CPU/PRINT159 connection, full posts, world/events, eleven-field tuple and compatibility. This is not kernel verification. These records establish the stated source reviews; they do not establish elaboration or kernel success.

All four sources are **SOURCE_ONLY_UNCOMPILED_NOT_SUBMITTED**. They are preserved with the original ledger and a [copy/readback ledger](../.lake/drafts/ApplyPRINT-preservation-r1373.json), under the same ignored local-draft directory. No Main entries or pins were added, and no Lean or remote host execution occurred. The connection targets the original contextual FirstReturn goal with runtime-spare obligations; complete evaluator, firmware and Reader closure remain pending. The remote host verification order below is unchanged.

The latest [print-kind leaf](../.lake/drafts/ApplyPRINT-kind-r1374.lean) extends the original uniform leaf to 148 lines and four audit requests. Its 32-line addition connects the original PRINT-kind FirstReturn goal. Incremental source review is complete: [A's corrected report](../.lake/drafts/ApplyPRINT-kind-review-A-r1340.json) records 10 checks and [B's corrected report](../.lake/drafts/ApplyPRINT-kind-review-B-r1376.json) records 14 checks, both with no errors. The reports correct the uniform tuple and original-three/new-four audit labels; the source is unchanged. These are source reviews, not kernel checks. The latest [complete composition](../.lake/drafts/ApplyPRINT-kind-composition-r1375.lean) is 3776 lines with 64 audit requests, SHA-256 `aa112cf9a98233e37e78618416fdd16cb18e4120693078e7e8f7dc2723038c6b`. Its [composition ledger](../.lake/drafts/ApplyPRINT-kind-composition-review-r1375.json) records six checks and no errors. Both drafts remain **SOURCE_ONLY_UNCOMPILED_NOT_SUBMITTED**; audit requests are not kernel results. The [latest preservation ledger](../.lake/drafts/ApplyPRINT-kind-preservation-r1375.json) records exact copies and these review boundaries. Older copies remain available for provenance.

An independent read review of the eight existing SEALED PRINT counterexample jobs has completed: 42 audits, no errors. Its [saved review](../.lake/drafts/PRINT-profile-eight-sealed-review-r1366.json), SHA-256 `2685739fde5e34bbb06ca5fbb924350b04b0e52e3b8cb2d2c81440417099ebef`, covers existing evidence; it does not upgrade any new PRINT draft or prove that the old fixture satisfies current contextual conditions.

## Next remote host verification order

All Lean computation remains remote-only. Once authenticated remote host access is usable, the planned order is:

1. Retrieve the failed 66-line collection-return diagnostic without replaying its job.
2. Verify the already prepared EQ2 main job or the independent 396-line GC tail; then verify the 128-line GC caller after the tail is SEALED.
3. Verify PRINT incrementally: the small 856-line PutChar provider, Name, Atom, finite printer, PRINT159, then Apply and mutual evaluator integration.

This order does not authorize a bulk submission of the 3417-line draft. Full firmware/context admission, Reader, I/O and evaluator mutual closure remain unfinished. Only corresponding remote host success and sealed evidence can advance verified counts.
