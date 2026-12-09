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

## Next remote host verification order

All Lean computation remains remote-only. Once authenticated remote host access is usable, the planned order is:

1. Retrieve the failed 66-line collection-return diagnostic without replaying its job.
2. Verify the already prepared EQ2 main job or the independent 396-line GC tail; then verify the 128-line GC caller after the tail is SEALED.
3. Verify PRINT incrementally: the small 856-line PutChar provider, Name, Atom, finite printer, PRINT159, then Apply and mutual evaluator integration.

This order does not authorize a bulk submission of the 3417-line draft. Full firmware/context admission, Reader, I/O and evaluator mutual closure remain unfinished. Only corresponding remote host success and sealed evidence can advance verified counts.
