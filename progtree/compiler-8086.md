# Sector Lisp → 8086 compiler

[All progress trees](README.md) · [Project README](../README.md)

End-to-end proof source and its full import chain are included, using the exact recovered compiler implementation. A fresh 2,820-job remote host dependency build passed with Lean 4.35.0-rc3 in 1,672.583 seconds. This compiler result is distinct from the original interpreter proof.

- [x] Implement the compiler in Lean.
  - [x] Parse and lower source — [Frontend.parse](../sLispCompiler/SlispCompiler/Frontend.lean#L123).
  - [x] Materialize data and emit native code — [Compiler.compile](../sLispCompiler/SlispCompiler/Compiler.lean#L264).
  - [x] Emit and link the complete image, including the patched runtime — [Full.compileImage](../sLispCompiler/SlispCompiler/FullCompiler.lean#L222) and [Full.compile](../sLispCompiler/SlispCompiler/FullCompiler.lean#L222).
  - [x] Resolve labels and emit instruction bytes — [assemble](../sLispCompiler/SlispCompiler/Assembler.lean#L112).
  - [x] Load image bytes into machine state — [loadImage](../sLispCompiler/SlispCompiler/Machine.lean#L27).
  - [x] Add modeled BIOS setup — [loadBiosImage](../sLispCompiler/SlispCompiler/BiosHarness.lean#L103).
- [x] Establish end-to-end correctness under the retained source/resource/environment contracts.
  - [x] Native code and patched runtime execute legally.
  - [x] Preserve the specified Lisp result, GC behavior and ordered READ/PRINT observations.
  - [x] Include loader/BIOS interfaces and reach the agreed exit.
  - [x] Retained final theorem: [`eventBiosCompleteValueCorrect`](../sLispCompiler/SlispCompiler/Correctness/FullImageEventBiosCompleteValueContract.lean#L46); its source contract and verification command are listed in [audit.md](../audit.md#8086-compiler-proof).
- [x] Include the final theorem and exact source import chain.
  - [x] [FullImageEventBiosCompleteValueContract.lean](../sLispCompiler/SlispCompiler/Correctness/FullImageEventBiosCompleteValueContract.lean) contains `eventBiosCompleteValueCorrect` and its explicit source/resource/environment contract.
  - [x] The included Assembler, Compiler, FullCompiler and Machine definitions match the recovered proof variant; the prior public helper implementations differed.


A finite source evaluation and explicit resource/environment conditions are premises. Compilation success alone does not prove arbitrary Lisp programs terminate. The linked implementation and complete proof source are included; the source evaluation, finite resource and BIOS/RAM contracts remain explicit.

The exact theorem and root command are listed in [audit.md](../audit.md#8086-compiler-proof).
