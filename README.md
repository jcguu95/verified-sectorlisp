## Semantics

1. ✅ **Sector Lisp evaluation, GC and I/O.** [Progress and code map](progtree/sectorlisp-semantics.md)
   We formalize the original 8086 implementation’s Lisp behavior: Eval/Evlis/Evcon/Apply, primitives, car-first garbage collection ([ABC garbage collector](https://justine.lol/sectorlisp2/)), and ordered READ/PRINT effects. The specification records results, state changes and BIOS events. See [concrete evaluation](SectorLisp/AssemblyConcreteEval.lean), [car-first evaluation](SectorLisp/AssemblyCarFirstEval.lean), [READ](SectorLisp/AssemblyRead.lean) and [PRINT](SectorLisp/AssemblyPrint.lean).

2. ✅ **8086 machine execution.** [Progress and code map](progtree/8086-semantics.md)
   The [8086 model](SectorLisp/Intel8086) describes registers, memory, instruction execution and control flow, including modeled interrupt behavior. The original interpreter and the compiler’s patched runtime are concrete machine code executed within this model. Their correctness connects machine execution to the Sector Lisp specification, under explicit representation, resource and BIOS/RAM assumptions.

3. 🚧 **WebAssembly machine and runtime semantics.** [Progress and code map](progtree/wasm-semantics.md)
   We use pinned Iris-Wasm Lean semantics for actual instructions, linear memory, globals, calls and browser host continuations. Our [Wasm proof project](wasm-interpreter-proof) connects selected exact interpreter binary windows to these semantics and proves their execution against the Sector Lisp specification. Whole shipped-module decoding, validation and canonical-import instantiation are connected in Lean, together with the initialized READ/Eval machine state. The full interpreter simulation remains *not established*. The existing [Wasm contract](sLispCompiler/SlispCompiler/Wasm/Contract.lean) and [backend documentation](sLispCompiler/docs/wasm-backend.md) describe the intended observations and instruction subset; they are not a completed formal machine semantics or runtime correctness proof.

## Implementations

### Compilers

1. ✅ **Our Sector Lisp → 8086 compiler, written in Lean, verified in Lean.** [Progress and code map](progtree/compiler-8086.md)

   Our [compiler](sLispCompiler) translates Sector Lisp source into native code together with a patched version of the original runtime.

   - ✅ **Correctness of successfully compiled programs.** [`eventBiosCompleteValueCorrect`](sLispCompiler/SlispCompiler/Correctness/FullImageEventBiosCompleteValueContract.lean) proves the expected Lisp value and ordered I/O under the stated source-evaluation, resource and environment contracts.
   - 🚧 **Compilation success.** Compilation success for all supported inputs within capacity limits is not yet proved.

2. ✅ **Our Sector Lisp → WebAssembly compiler backend, written in Lean.** [Progress and code map](progtree/compiler-wasm.md)

   The [Wasm backend](sLispCompiler/docs/wasm-backend.md) emits WebAssembly text, which is encoded to binary and executed in Wasmtime, with its own runtime for evaluation, GC, READ and PRINT.

   - ✅ **Finite validation.** Retained records show 780 program comparisons against our Lean interpreter and the original 8086 interpreter, covering 40 declared semantic rule families and 32 additional unit/CLI checks. These are finite tests, not a formal correctness proof.
   - 🚧 **Formal compiler and runtime correctness proofs.** Wasm correctness is *not established*. The 8086 correctness theorem does not establish Wasm correctness.
   - ✅ **Browser interpreter integration.** The runtime is also reused by the standalone browser interpreter below.

### Interpreters

1. ✅ **Original Sector Lisp interpreter, written in 8086, with Eval correctness verified in Lean.** [Progress and code map](progtree/interpreter-8086.md)

   We start with the original [Sector Lisp interpreter](https://github.com/jart/sectorlisp), written in [8086 assembly](https://github.com/jart/sectorlisp/blob/162c845c1dc3d0ac445951b6ef5af9f660682143/sectorlisp.S). We pin its source revision and build configuration, then assemble and link it into a 512-byte binary. The exact bytes are represented by `Binary.bytes` in [Binary.lean](SectorLisp/X86/Binary.lean).

   - ✅ **Eval correctness — entry theorem here:** [`original_interpreter_eval_correct`](SectorLisp/X86/OriginalInterpreterEvalCorrect.lean#L122). The commented entry proves actual Eval execution, the expected result, final state and ordered I/O under explicit source-evaluation/resource, initial-state, valid-data and keyboard/IRET-only PRINT contracts. Its conclusion is proved equivalent to the complete existing theorem.
     This is an Eval-procedure guarantee, not a boot, resource-exhaustion or physical-display proof. The legacy completion claim remains withdrawn because of its [impossible firmware assumption](SectorLisp/X86/FirmwareCounterstateKernelCheck.lean).

2. ✅ **Our Sector Lisp interpreter, written in Lean.** [Progress and code map](progtree/interpreter-lean.md)

   The independent [sLispInterpreter](sLispInterpreter) evaluates source directly, with a REPL, dynamic bindings, GC, READ and PRINT; it uses neither the compiler nor a CPU simulator.

   - ✅ **Finite validation.** Comparisons against the original 8086 implementation have passed. These tests are not a formal correctness proof.
   - 🚧 **Formal correctness proof.** Correctness of the executable interpreter against the formal evaluation relation is *not established*.

3. ✅ **Our Sector Lisp interpreter, written in WebAssembly.** [Progress and code map](progtree/interpreter-wasm.md)

   - ✅ **Web demo.** [Try it online](https://jcguu95.github.io/verified-sectorlisp/).
   - 🚧 **Formal correctness proof.**

*Work aided by Muse Spark, Codex, Claude.*
