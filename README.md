## Semantics

1. ✅ **Sector Lisp evaluation, GC and I/O.** [Progress and code map](progtree/sectorlisp-semantics.md)
   We formalize the original 8086 implementation’s Lisp behavior: Eval/Evlis/Evcon/Apply, primitives, car-first garbage collection ([ABC garbage collector](https://justine.lol/sectorlisp2/)), and ordered READ/PRINT effects. The specification records results, state changes and BIOS events. See [concrete evaluation](SectorLisp/AssemblyConcreteEval.lean), [car-first evaluation](SectorLisp/AssemblyCarFirstEval.lean), [READ](SectorLisp/AssemblyRead.lean) and [PRINT](SectorLisp/AssemblyPrint.lean).

2. ✅ **8086 machine execution.** [Progress and code map](progtree/8086-semantics.md)
   The [8086 model](SectorLisp/Intel8086) describes registers, memory, instruction execution and control flow, including modeled interrupt behavior. The original interpreter and the compiler’s patched runtime are concrete machine code executed within this model. Their correctness connects machine execution to the Sector Lisp specification, under explicit representation, resource and BIOS/RAM assumptions.

3. 🚧 **WebAssembly machine and runtime semantics.** [Progress and code map](progtree/wasm-semantics.md)
   We use pinned Iris-Wasm Lean semantics for actual instructions, linear memory, globals, calls and browser host continuations. Our [Wasm proof project](wasm-interpreter-proof) connects selected exact interpreter binary windows to these semantics and proves their execution against the Sector Lisp specification. Whole shipped-module decoding, validation and canonical-import instantiation are connected in Lean, together with the initialized READ/Eval machine state. The full interpreter simulation remains *not established*. The existing [Wasm contract](sLispCompiler/SlispCompiler/Wasm/Contract.lean) and [backend documentation](sLispCompiler/docs/wasm-backend.md) describe the intended observations and instruction subset; they are not a completed formal machine semantics or runtime correctness proof.

## Implementations

### Compilers

1. ✅ **Our Sector Lisp → 8086 compiler, [written in Lean](sLispCompiler), verified in Lean.** [Progress and code map](progtree/compiler-8086.md)

   - ✅ **Compiler correctness, assuming successful compilation.** [`eventBiosCompleteValueCorrect`](sLispCompiler/SlispCompiler/Correctness/FullImageEventBiosCompleteValueContract.lean#L46).
   - 🚧 **Proof that every supported program within capacity limits compiles successfully.**

2. ✅ **Our Sector Lisp → WebAssembly compiler, written in Lean.** [Progress and code map](progtree/compiler-wasm.md)

   - ✅ **Tests.** Passed [comparisons against original Sector Lisp](sLispCompiler/scripts/wasm-check.py) and [unit tests](sLispCompiler/scripts/wasm-unit-check.py); [rerun instructions](sLispCompiler/docs/wasm-backend.md#reproduce-the-compiler-validation).
   - 🚧 **Formal compiler and runtime correctness proofs.**

### Interpreters

1. ✅ **[Original Sector Lisp interpreter](https://github.com/jart/sectorlisp/blob/162c845c1dc3d0ac445951b6ef5af9f660682143/sectorlisp.S), written in 8086, verified in Lean.** [Progress and code map](progtree/interpreter-8086.md)

   - ✅ **Eval correctness.** [`original_interpreter_eval_correct`](SectorLisp/X86/OriginalInterpreterEvalCorrect.lean#L122).
   - ✅ **GC correctness.** [`gc_collection_lisp_refines_budget`](SectorLisp/X86/GcCollectionBudget.lean#L23).

2. ✅ **Our Sector Lisp interpreter, [written in Lean](sLispInterpreter).** [Progress and code map](progtree/interpreter-lean.md)

   - ✅ **Tests.** Passed [comparisons against original Sector Lisp](sLispInterpreter/scripts/source-check.py), [unit tests](sLispInterpreter/SourceTests.lean), and [CLI/REPL tests](sLispInterpreter/scripts/source-main-tests.py); [rerun instructions](sLispInterpreter/docs/sectorlisp-interpreter.md#independent-verification).
   - 🚧 **Formal correctness proof.**

3. ✅ **Our Sector Lisp interpreter, written in WebAssembly.** [Progress and code map](progtree/interpreter-wasm.md)

   - ✅ **Web demo.** [Try it online](https://jcguu95.github.io/verified-sectorlisp/).
   - 🚧 **Formal correctness proof.**

*Work aided by Muse Spark, Codex, Claude.*
