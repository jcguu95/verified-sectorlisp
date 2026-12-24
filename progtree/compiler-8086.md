# Sector Lisp → 8086 compiler

[All progress trees](README.md) · [Project README](../README.md)

Completed end-to-end result within its explicit contracts, with a remaining public-source delivery gap. This compiler result is distinct from the original interpreter proof.

- [x] Implement the compiler in Lean.
  - [x] Parse and lower source — [Frontend.parse](../sLispCompiler/SlispCompiler/Frontend.lean#L123).
  - [x] Materialize data and emit native code — [Compiler.compile](../sLispCompiler/SlispCompiler/Compiler.lean#L248).
  - [x] Emit and link the complete image, including the patched runtime — [Full.compileImage](../sLispCompiler/SlispCompiler/FullCompiler.lean#L74) and [Full.compile](../sLispCompiler/SlispCompiler/FullCompiler.lean#L219).
  - [x] Resolve labels and emit instruction bytes — [assemble](../sLispCompiler/SlispCompiler/Assembler.lean#L71).
  - [x] Load image bytes into machine state — [loadImage](../sLispCompiler/SlispCompiler/Machine.lean#L11).
  - [x] Add modeled BIOS setup — [loadBiosImage](../sLispCompiler/SlispCompiler/BiosHarness.lean#L103).
- [x] Establish end-to-end correctness under the retained source/resource/environment contracts.
  - [x] Native code and patched runtime execute legally.
  - [x] Preserve the specified Lisp result, GC behavior and ordered READ/PRINT observations.
  - [x] Include loader/BIOS interfaces and reach the agreed exit.
  - [x] Retained final theorem: `eventBiosCompleteValueCorrect` in `FullImageEventBiosCompleteValueContract.lean`; retained successful Lean verification is recorded in the [project README](../README.md).
- [ ] Complete public delivery of the final theorem’s source and exact verification closure.
  - [ ] Publish `FullImageEventBiosCompleteValueContract.lean` and the dependencies needed to reproduce that retained result. This file is not currently present in the public tree, so no source-line link is claimed.
  - [ ] Add line links to its resource/environment contract and final theorem after publication.

A finite source evaluation and explicit resource/environment conditions are premises. Compilation success alone does not prove arbitrary Lisp programs terminate. The source links above identify the public implementation; they do not substitute for the missing final proof source.
