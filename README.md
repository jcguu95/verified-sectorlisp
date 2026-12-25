## Semantics

1. ✅ **Sector Lisp evaluation, GC and I/O.** ([progtree](progtree/sectorlisp-semantics.md))

   - **Evaluation.** [Eval/Evlis/Evcon/Apply](SectorLisp/AssemblyCarFirstEval.lean).
   - **GC.** [Car-first collection](SectorLisp/AssemblyCarFirstGc.lean).
   - **I/O.** [READ](SectorLisp/AssemblyRead.lean) and [PRINT](SectorLisp/AssemblyPrint.lean).

2. ✅ **8086 machine model.** ([progtree](progtree/8086-semantics.md))

   - **Model.** [Registers, memory, instructions and interrupts](SectorLisp/Intel8086).

3. ✅ **WebAssembly machine model.** ([progtree](progtree/wasm-semantics.md))

   - **Model.** Reused from [Iris-Wasm](https://github.com/elefthei/iris-wasm-lean), with [pinned dependencies](wasm-interpreter-proof/lakefile.toml).

## Implementations

### Compilers

1. ✅ **Our Sector Lisp → 8086 compiler, [written in Lean](sLispCompiler), verified in Lean.** ([progtree](progtree/compiler-8086.md))

   - ✅ **Tests.** Passed [comparisons against original Sector Lisp](sLispCompiler/FullTests.lean) and [Unicorn checks](sLispCompiler/scripts/emulator-check.py); [rerun instructions](sLispCompiler/docs/emulator-validation.md#commands-and-execution-flow).
   - ✅ **Compiler correctness, assuming successful compilation.** [`eventBiosCompleteValueCorrect`](sLispCompiler/SlispCompiler/Correctness/FullImageEventBiosCompleteValueContract.lean#L46).
   - 🚧 **Proof that every supported program within capacity limits compiles successfully.**

2. ✅ **Our Sector Lisp → WebAssembly compiler, [written in Lean](sLispCompiler/SlispCompiler/Wasm).** ([progtree](progtree/compiler-wasm.md))

   - ✅ **Tests.** Passed [comparisons against original Sector Lisp](sLispCompiler/scripts/wasm-check.py) and [unit tests](sLispCompiler/scripts/wasm-unit-check.py); [rerun instructions](sLispCompiler/docs/wasm-backend.md#reproduce-the-compiler-validation).
   - 🚧 **Formal compiler and runtime correctness proofs.**

### Interpreters

1. ✅ **[Original Sector Lisp interpreter](https://github.com/jart/sectorlisp/blob/162c845c1dc3d0ac445951b6ef5af9f660682143/sectorlisp.S), written in 8086, verified in Lean.** ([progtree](progtree/interpreter-8086.md))

   - ✅ **Tests.** Passed [differential and expected-result tests](sLispCompiler/FullTests.lean); [rerun instructions](sLispCompiler/docs/emulator-validation.md#commands-and-execution-flow).
   - ✅ **Eval correctness.** [`original_interpreter_eval_correct`](SectorLisp/X86/OriginalInterpreterEvalCorrect.lean#L122).
   - ✅ **GC correctness.** [`original_interpreter_gc_correct`](SectorLisp/X86/OriginalInterpreterGcCorrect.lean#L151).

2. ✅ **Our Sector Lisp interpreter, [written in Lean](sLispInterpreter).** ([progtree](progtree/interpreter-lean.md))

   - ✅ **Tests.** Passed [comparisons against original Sector Lisp](sLispInterpreter/scripts/source-check.py), [unit tests](sLispInterpreter/SourceTests.lean), and [CLI/REPL tests](sLispInterpreter/scripts/source-main-tests.py); [rerun instructions](sLispInterpreter/docs/sectorlisp-interpreter.md#independent-verification).
   - 🚧 **Formal correctness proof.**

3. ✅ **Our Sector Lisp interpreter, [written in WebAssembly](sLispCompiler/browser-interpreter).** ([progtree](progtree/interpreter-wasm.md), [web demo](https://jcguu95.github.io/verified-sectorlisp/))

   - ✅ **Tests.** Passed [runtime comparisons](sLispCompiler/browser-interpreter/test.js), [host/resource tests](sLispCompiler/browser-interpreter/test-extra.js), and [example tests](sLispCompiler/browser-interpreter/test-examples.js); [rerun instructions](sLispCompiler/browser-interpreter/README.md#validation).
   - 🚧 **Formal correctness proof.**

*Work aided by Muse Spark, Codex, Claude.*
