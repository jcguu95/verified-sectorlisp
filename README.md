## Semantics

1. ✅ **Sector Lisp evaluation, GC and I/O.**
   We formalize the original 8086 implementation’s Lisp behavior: Eval/Evlis/Evcon/Apply, primitives, car-first garbage collection ([ABC garbage collector](https://justine.lol/sectorlisp2/)), and ordered READ/PRINT effects. The specification records results, state changes and BIOS events. See [concrete evaluation](SectorLisp/AssemblyConcreteEval.lean), [car-first evaluation](SectorLisp/AssemblyCarFirstEval.lean), [READ](SectorLisp/AssemblyRead.lean) and [PRINT](SectorLisp/AssemblyPrint.lean).

2. ✅ **8086 machine execution.**
   The [8086 model](SectorLisp/Intel8086) describes registers, memory, instruction execution and control flow, including modeled interrupt behavior. The original interpreter and the compiler’s patched runtime are concrete machine code executed within this model. Their correctness connects machine execution to the Sector Lisp specification, under explicit representation, resource and BIOS/RAM assumptions.

3. 🚧 **WebAssembly machine and runtime semantics.**
   We use pinned Iris-Wasm Lean semantics for actual instructions, linear memory, globals, calls and browser host continuations. Our [Wasm proof project](wasm-interpreter-proof) connects selected exact interpreter binary windows to these semantics and proves their execution against the Sector Lisp specification. Complete module decoding/validation/instantiation and the full interpreter simulation are *not established*. The existing [Wasm contract](sLispCompiler/SlispCompiler/Wasm/Contract.lean) and [backend documentation](sLispCompiler/docs/wasm-backend.md) describe the intended observations and instruction subset; they are not a completed formal machine semantics or runtime correctness proof.

## Implementations

### Compilers

1. ✅ **Our Sector Lisp → 8086 compiler, written in Lean, verified in Lean.**

   Our [compiler](sLispCompiler) translates Sector Lisp source into native code together with a patched version of the original runtime.

   - ✅ **End-to-end correctness proof.** The theorem `eventBiosCompleteValueCorrect`, with retained successful Lean verification evidence, establishes that, when compilation succeeds and the source evaluation satisfies the stated resource and environment contracts, the loaded program has a legal execution that produces the expected Lisp value and observable I/O, and reaches the agreed exit. This includes native code, runtime, GC, READ/PRINT and loader interfaces.
   - 🚧 **Public theorem source.** The theorem’s source is retained in `FullImageEventBiosCompleteValueContract.lean`; publication of that file to this repository is pending.

2. ✅ **Our Sector Lisp → WebAssembly compiler backend, written in Lean.**

   The [Wasm backend](sLispCompiler/docs/wasm-backend.md) emits WebAssembly text, which is encoded to binary and executed in Wasmtime, with its own runtime for evaluation, GC, READ and PRINT.

   - ✅ **Finite validation.** Retained records show 780 program comparisons against our Lean interpreter and the original 8086 interpreter, covering 40 declared semantic rule families and 32 additional unit/CLI checks. These are finite tests, not a formal correctness proof.
   - 🚧 **Formal compiler and runtime correctness proofs.** Wasm correctness is *not established*. The 8086 correctness theorem does not establish Wasm correctness.
   - ✅ **Browser interpreter integration.** The runtime is also reused by the standalone browser interpreter below.

### Interpreters

1. ✅ **Original Sector Lisp interpreter, written in 8086, verified in Lean.**

   We start with the original [Sector Lisp interpreter](https://github.com/jart/sectorlisp), written in [8086 assembly](https://github.com/jart/sectorlisp/blob/162c845c1dc3d0ac445951b6ef5af9f660682143/sectorlisp.S). We pin its source revision and build configuration, then assemble and link it into a 512-byte binary. The exact bytes are represented by `Binary.bytes` in [Binary.lean](SectorLisp/X86/Binary.lean).

   Using our 8086 machine semantics and Sector Lisp semantics, we prove that these instructions evaluate Lisp expressions as specified: **the interpreter returns a pointer to the expected Lisp value in memory, with the specified state changes and ordered input/output events.**

   - ✅ **Correctness proof.** The central theorem is [`runtime_eval_budget_semantic_first_return_refines`](SectorLisp/X86/RuntimeBudgetSemanticFirstReturnRefinement.lean#L17). Under its finite-evaluation, resource, initial-state and BIOS contracts, it establishes a legal execution from the Eval procedure entry to its caller, together with correctness of the result, final state and events. The proofs include GC copying and movement, READ input consumption and PRINT output. They do not establish correctness of the entire boot process or termination for arbitrary input.

2. ✅ **Our Sector Lisp interpreter, written in Lean.**

   The independent [sLispInterpreter](sLispInterpreter) evaluates source directly, with a REPL, dynamic bindings, GC, READ and PRINT; it uses neither the compiler nor a CPU simulator.

   - ✅ **Finite validation.** Comparisons against the original 8086 implementation have passed. These tests are not a formal correctness proof.
   - 🚧 **Formal correctness proof.** Correctness of the executable interpreter against the formal evaluation relation is *not established*.
   - ✅ **Limited reference interpreter.** The compiler also contains [SourceEval](sLispCompiler/SlispCompiler/SourceEval.lean) for a limited subset.
     - 🚧 **Formal correctness proof.** A theorem connecting this executable reference evaluator to the formal evaluation relation is *not established*.

3. ✅ **Our Sector Lisp interpreter, written in WebAssembly.**

   The [browser interpreter](sLispCompiler/browser-interpreter/README.md) reads and evaluates Sector Lisp source directly in the browser. It reuses `runtime-core.wat` and `runtime-io.wat` for evaluation, primitives, car-first GC, READ and PRINT. It does not require running the Lean compiler in the browser.

   - ✅ **Standalone demo.** [Try it in your browser](https://jcguu95.github.io/verified-sectorlisp/). A single HTML file embeds the interpreter and its Worker, with editable source, separate READ input, examples, Run, Stop and Reset. It requires no extension or external script.
   - ✅ **Examples.** The demo includes an indented metacircular evaluator, Church numerals with addition and multiplication, symbolic differentiation, and tree/list operations.
   - ✅ **Finite validation.** All 780 sealed runtime cases and 733 direct-text cases pass, covering all 40 declared runtime rule families. Additional host/resource, packaged Worker and UI logic tests pass. These are finite tests, not a formal correctness proof.
   - ✅ **Chrome interaction check.** Four advanced examples, Canvas drawing pass in headless Chrome with the demo HTML loaded in memory.
   - 🚧 **Browser acceptance.** Deployment of the updated demo to the LAN server and Firefox/file-loading behavior are pending verification.
   - 🚧 **Formal interpreter correctness proof.** Correctness against the Sector Lisp specification is *not established*.
     - ✅ **GC and object/list PRINT.** [Lean proofs](wasm-interpreter-proof) cover complete native car-first collect/value preservation, character and symbol-name output, and complete mutually recursive object/list PRINT under explicit finite-evaluation, representation and resource assumptions.
     - ✅ **READ key step.** [`read_key_refines`](wasm-interpreter-proof/SectorLispWasm/ReadKeyRefinement.lean) proves the complete native key read, raw cache, normalized pending byte, input consumption and keyboard-before-echo events under explicit ASCII/host assumptions. Complete recursive scanner correctness is proved below; complete READ and initialization remain open.
     - ✅ **Complete recursive scanner.** [`scan_refines`](wasm-interpreter-proof/SectorLispWasm/ScanRefinement.lean) proves actual native scanner execution against the original `scanToken` specification, including token bytes, raw cache, normalized lookahead, remaining input, ordered echo/events and exact fuel consumption. Scratch writes preserve memory below scratch and represented heap cells in that region. The proof uses source induction under explicit ASCII, representation, runtime and finite-resource assumptions; it assumes no recursive callee execution.
     - ✅ **Native name comparison.** [`eq_token_correct`](wasm-interpreter-proof/SectorLispWasm/EqTokenCorrect.lean) proves actual call27, both range/NUL checks, the complete byte-comparison loop and the original caller return, retaining the whole store. [`eq_token_spelling_refines`](wasm-interpreter-proof/SectorLispWasm/EqTokenSpelling.lean) connects arbitrary-length represented names without embedded NUL to spelling equality. Concrete bindings, nonwrapping addresses and finite readable memory are explicit; complete name interning is proved below; READ remains open.
     - ✅ **Complete name search.** [`intern_search_call`](wasm-interpreter-proof/SectorLispWasm/InternSearch.lean) proves actual call28, cache assignment and the complete ordered search of the 12-entry builtin pointer table followed by contiguous dynamic names. Every comparison, NUL byte walk and loop iteration is constructed by source induction. It returns the first `firstInitialName` match or reaches the exact new-name creation code, under explicit table/name representations and finite bounds. Complete name creation is proved below; initialization and READ remain open.
     - ✅ **Name-copy and creation tail.** [`intern_copy_correct`](wasm-interpreter-proof/SectorLispWasm/InternCopyCorrect.lean) constructs every actual copy-loop iteration, preserving the scratch token under explicit disjointness and memory bounds. [`intern_new_tail_correct`](wasm-interpreter-proof/SectorLispWasm/InternNewTail.lean) completes copying, NUL storage, frontier assignment and native caller return from the prepared copy frame. The capacity guard and copied name representation are also proved. Creation entry and complete `internName` are proved below; integration with READ remains open.
     - ✅ **Complete name interning.** [`intern_correct`](wasm-interpreter-proof/SectorLispWasm/InternCorrect.lean) proves actual native call28 implements the independent `internName` specification: return the first existing match, or create exactly one NUL-terminated name and advance the frontier. The proof constructs every search, capacity check, copy and return; [`intern_result_representation`](wasm-interpreter-proof/SectorLispWasm/InternCorrect.lean) preserves the old ordered records and represents the one appended record. Builtin pointers, old spellings, disjoint scratch and physical heap fields are retained under explicit layout and finite-resource assumptions. Initial table compatibility, complete READ and Eval/Apply integration remain open.
     - ✅ **Atomic READ.** [`read_object_atom_refines`](wasm-interpreter-proof/SectorLispWasm/ReadObjectRefinement.lean) proves actual native object29 implements every non-opening derivation of the existing `ReadObject` specification, including the symbol result, ordered names, frontier, cache, pending byte and preserved heap. The real entry/tick, delimiter test, intern28 and caller return are constructed under explicit finite-resource and representation assumptions.
     - ✅ **Reader state and NIL list.** [`read_scan_refines`](wasm-interpreter-proof/SectorLispWasm/ReadScanner.lean) connects the complete native scanner to the existing source reader state, retaining names, builtin pointers, represented heap, memory capacity and reader limits. [`read_list_nil_correct`](wasm-interpreter-proof/SectorLispWasm/ReadListNil.lean) proves the complete native list30 close-token branch: entry/tick, scanner, saved token length, actual `)` comparison, hit30 and caller return, with exact input consumption and projected ordered echo/events. The READ29/30/31 binary slices are kernel decoded. General cons/list recursion and read_value31 pending-reset compatibility remain open.
     - 🚧 **Complete interpreter theorem.** Complete READ, PRINT integration with Eval/Apply, mutual Eval and module instantiation remain open. The 8086 proof does not supply Wasm execution correctness.

*Work aided by Muse Spark, Codex, Claude.*
