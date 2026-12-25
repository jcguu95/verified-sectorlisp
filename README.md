## Semantics

1. ✅ **Sector Lisp evaluation, GC and I/O.** [Progress and code map](progtree/sectorlisp-semantics.md)
   We formalize the original 8086 implementation’s Lisp behavior: Eval/Evlis/Evcon/Apply, primitives, car-first garbage collection ([ABC garbage collector](https://justine.lol/sectorlisp2/)), and ordered READ/PRINT effects. The specification records results, state changes and BIOS events. See [concrete evaluation](SectorLisp/AssemblyConcreteEval.lean), [car-first evaluation](SectorLisp/AssemblyCarFirstEval.lean), [READ](SectorLisp/AssemblyRead.lean) and [PRINT](SectorLisp/AssemblyPrint.lean).

2. ✅ **8086 machine execution.** [Progress and code map](progtree/8086-semantics.md)
   The [8086 model](SectorLisp/Intel8086) describes registers, memory, instruction execution and control flow, including modeled interrupt behavior. The original interpreter and the compiler’s patched runtime are concrete machine code executed within this model. Instruction and procedure proofs use explicit representation, resource and BIOS/RAM assumptions. The legacy original-interpreter central contract has the firmware defect described below; complete usable correctness is not established.

3. 🚧 **WebAssembly machine and runtime semantics.** [Progress and code map](progtree/wasm-semantics.md)
   We use pinned Iris-Wasm Lean semantics for actual instructions, linear memory, globals, calls and browser host continuations. Our [Wasm proof project](wasm-interpreter-proof) connects selected exact interpreter binary windows to these semantics and proves their execution against the Sector Lisp specification. Whole current shipped-module decoding, validation and deterministic canonical-import/data initialization are connected in Lean. Current reader profiles and full finite READ simulation are proved under explicit representation/resource bounds. Current warm-up and initialized full READ are proved with explicit finite input/resource and host bounds, including first-scan memory growth. Current evaluator/printer/copier profiles and four mutual source-certified simulations are now integrated, including initialized Eval. Actual initialized parsing now supplies the full state for Eval(root,NIL), including the host cache/pending reset, separate source/runtime READ streams and exact combined fuel/steps. Canonical GC outcomes and ordinary application GC certificates are now derived from finite tree/heap invariants; native16 retains full evaluator state. Global child-certificate existence, complete primitive annotations, representation invariants and remaining resource/failure obligations remain open. The full interpreter simulation remains *not established*. The existing [Wasm contract](sLispCompiler/SlispCompiler/Wasm/Contract.lean) and [backend documentation](sLispCompiler/docs/wasm-backend.md) describe the intended observations and instruction subset; they are not a completed formal machine semantics or runtime correctness proof.

Original binding operations now preserve allocation history. [`assoc_live`](wasm-interpreter-proof/SectorLispWasm/RepairedBindingHeapInvariant.lean) derives live lookup results from valid source heaps. [`pairlis_invariant`](wasm-interpreter-proof/SectorLispWasm/RepairedBindingHeapInvariant.lean) covers every finite original Pairlis branch, preserving the binding-before-environment write order, old cells and the full heap invariant. A live initial environment gives a live, finite represented result; parameter/argument liveness and post-Pairlis shape are derived. [`pairlis_simulation_with_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedBindingHeapSimulation.lean) combines these conclusions with the complete current native14 simulation and its existing explicit physical/resource duties. Latest remote host validation: 2,895 build jobs and 428 relevant current declaration audits, standard axioms only; [receipt](wasm-interpreter-proof/evidence/repaired-binding-heap-proof.json). Full Eval/Apply invariants, actual partial atomic-field domains and interpreter correctness remain open.

Original READ now derives its own heap shape: every finite Read/ReadObject/ReadList branch preserves ordered allocation, a filled prefix, a fresh suffix and existing cells, and returns a live root. [`SourceHeap.initialized_read`](wasm-interpreter-proof/SectorLispWasm/RepairedReadHeapInvariant.lean#L113) derives a finite represented tree from the actual empty initial source heap. [`parsed_gc_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedParsedHeapInvariant.lean#L10) constructs canonical source GC certificates using that derived shape, leaving mark and copied-tree space bounds explicit. It does not introduce a new browser GC call. remote host Lean validation: 2,891 build jobs and 420 relevant current declaration audits, standard axioms only; [source-bound receipt](wasm-interpreter-proof/evidence/repaired-source-heap-proof.json). Global Eval/Apply heap invariants, child-certificate existence and complete interpreter correctness remain open.

## Implementations

### Compilers

1. ✅ **Our Sector Lisp → 8086 compiler, written in Lean, verified in Lean.** [Progress and code map](progtree/compiler-8086.md)

   Our [compiler](sLispCompiler) translates Sector Lisp source into native code together with a patched version of the original runtime.

   - ✅ **End-to-end correctness proof.** The theorem `eventBiosCompleteValueCorrect`, with retained successful Lean verification evidence, establishes that, when compilation succeeds and the source evaluation satisfies the stated resource and environment contracts, the loaded program has a legal execution that produces the expected Lisp value and observable I/O, and reaches the agreed exit. This includes native code, runtime, GC, READ/PRINT and loader interfaces.
   - 🚧 **Public theorem source.** The theorem’s source is retained in `FullImageEventBiosCompleteValueContract.lean`; publication of that file to this repository is pending.

2. ✅ **Our Sector Lisp → WebAssembly compiler backend, written in Lean.** [Progress and code map](progtree/compiler-wasm.md)

   The [Wasm backend](sLispCompiler/docs/wasm-backend.md) emits WebAssembly text, which is encoded to binary and executed in Wasmtime, with its own runtime for evaluation, GC, READ and PRINT.

   - ✅ **Finite validation.** Retained records show 780 program comparisons against our Lean interpreter and the original 8086 interpreter, covering 40 declared semantic rule families and 32 additional unit/CLI checks. These are finite tests, not a formal correctness proof.
   - 🚧 **Formal compiler and runtime correctness proofs.** Wasm correctness is *not established*. The 8086 correctness theorem does not establish Wasm correctness.
   - ✅ **Browser interpreter integration.** The runtime is also reused by the standalone browser interpreter below.

### Interpreters

1. 🚧 **Original Sector Lisp interpreter, written in 8086, with Lean proof work.** [Progress and code map](progtree/interpreter-8086.md)

   We start with the original [Sector Lisp interpreter](https://github.com/jart/sectorlisp), written in [8086 assembly](https://github.com/jart/sectorlisp/blob/162c845c1dc3d0ac445951b6ef5af9f660682143/sectorlisp.S). We pin its source revision and build configuration, then assemble and link it into a 512-byte binary. The exact bytes are represented by `Binary.bytes` in [Binary.lean](SectorLisp/X86/Binary.lean).

   We model the exact interpreter bytes and retain instruction, GC, READ and PRINT subproofs. Complete usable interpreter correctness is **not established**: the legacy central theorem requires an impossible global PRINT firmware assumption.

   - 🚧 **Legacy conditional theorem.** [`runtime_eval_budget_semantic_first_return_refines`](SectorLisp/X86/RuntimeBudgetSemanticFirstReturnRefinement.lean) has a global `PrintObservedFirmwareEnvironment` premise. The [counterstate proof](SectorLisp/X86/FirmwareCounterstateKernelCheck.lean) shows this environment has no inhabitant: its supply condition demands successful BIOS handling even for memory with an undecodable handler. The theorem therefore cannot be instantiated for an actual interpreter execution. This is a contract defect, not a kernel inconsistency; the firmware compatibility boundary and the central theorem need repair.
   - **Verify the counterstate from the repository root:**

     ```sh
     lake build SectorLisp.X86.FirmwareCounterstateKernelCheck
     ```

2. ✅ **Our Sector Lisp interpreter, written in Lean.** [Progress and code map](progtree/interpreter-lean.md)

   The independent [sLispInterpreter](sLispInterpreter) evaluates source directly, with a REPL, dynamic bindings, GC, READ and PRINT; it uses neither the compiler nor a CPU simulator.

   - ✅ **Finite validation.** Comparisons against the original 8086 implementation have passed. These tests are not a formal correctness proof.
   - 🚧 **Formal correctness proof.** Correctness of the executable interpreter against the formal evaluation relation is *not established*.
   - ✅ **Limited reference interpreter.** The compiler also contains [SourceEval](sLispCompiler/SlispCompiler/SourceEval.lean) for a limited subset.
     - 🚧 **Formal correctness proof.** A theorem connecting this executable reference evaluator to the formal evaluation relation is *not established*.

3. ✅ **Our Sector Lisp interpreter, written in WebAssembly.** [Progress and code map](progtree/interpreter-wasm.md)

   The [browser interpreter](sLispCompiler/browser-interpreter/README.md) reads and evaluates Sector Lisp source directly in the browser. It reuses `runtime-core.wat` and `runtime-io.wat` for evaluation, primitives, car-first GC, READ and PRINT. It does not require running the Lean compiler in the browser.

   - ✅ **Standalone demo.** [Try it in your browser](https://jcguu95.github.io/verified-sectorlisp/). A single HTML file embeds the interpreter and its Worker, with editable source, separate READ input, examples, Run, Stop and Reset. It requires no extension or external script.
   - ✅ **Examples.** The demo includes an indented metacircular evaluator, Church numerals with addition and multiplication, symbolic differentiation, and tree/list operations.
   - ✅ **Finite validation.** All 780 sealed runtime cases and 733 direct-text cases pass, covering all 40 declared runtime rule families. Additional host/resource, packaged Worker and UI logic tests pass. These are finite tests, not a formal correctness proof.
   - ✅ **Chrome interaction check.** Four advanced examples, Canvas drawing pass in headless Chrome with the demo HTML loaded in memory.
   - ✅ **GitHub Pages deployment.** The updated demo is published at [GitHub Pages](https://jcguu95.github.io/verified-sectorlisp/), with a successful deployment workflow.
   - 🚧 **Formal interpreter correctness proof.** Correctness against the Sector Lisp specification is *not established*.

## Check the current WASM proof entries

These eleven commands run from the repository root using the standard elan installation. The [small Lean checker](scripts/CheckProof.lean) selects the project's committed toolchain, prepares dependencies with Lake, rechecks the actual entry source and prints the named declaration's type and axioms. It rejects `sorryAx` and nonstandard axioms without changing kernel checking. Unchanged dependencies can use Lake's cache; each entry source is rechecked.

These are partial proofs with the hypotheses stated in their sources. They do not establish complete WASM interpreter correctness. Their display here is independent of the proposed evidence cleanup; the existing evidence files remain in this repository.

- **Whole shipped WASM module decoding** — [`SectorLisp.WasmBridge.RepairedWholeModule.decoded`](wasm-interpreter-proof/SectorLispWasm/RepairedWholeModule.lean). Decodes the complete current 4,603-byte artifact.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedWholeModule SectorLisp.WasmBridge.RepairedWholeModule.decoded
  ```

- **Deterministic initialized store** — [`SectorLisp.WasmBridge.RepairedData.shipped_instantiates`](wasm-interpreter-proof/SectorLispWasm/RepairedData.lean). Instantiates the current module with canonical imports and initialized data.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedData SectorLisp.WasmBridge.RepairedData.shipped_instantiates
  ```

- **Initialized source-certified Eval** — [`SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator.certified_eval`](wasm-interpreter-proof/SectorLispWasm/RepairedInitializedEvaluator.lean). Requires the explicit source certificates, representations and finite resource/host bounds; full interpreter correctness remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedInitializedEvaluator SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator.certified_eval
  ```

- **Initialized READ followed by Eval** — [`SectorLisp.WasmBridge.RepairedReader.ParsedProgram.original_read_program`](wasm-interpreter-proof/SectorLispWasm/RepairedParsedProgram.lean). Actual initialized READ and stream/reset boundary are derived; evaluator certificates and resource bounds remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedParsedProgram SectorLisp.WasmBridge.RepairedReader.ParsedProgram.original_read_program
  ```

- **Current native collector execution** — [`SectorLisp.WasmBridge.RepairedReader.CanonicalGc.current`](wasm-interpreter-proof/SectorLispWasm/RepairedCanonicalCollect.lean). Derives collector execution from current represented state, ordered heap and explicit fuel/space bounds.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCanonicalCollect SectorLisp.WasmBridge.RepairedReader.CanonicalGc.current
  ```

- **Initial original READ heap shape** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.initialized_read`](wasm-interpreter-proof/SectorLispWasm/RepairedReadHeapInvariant.lean). Derives the complete ordered, filled, fresh heap and finite represented root from original READ starting with the actual empty heap.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.initialized_read
  ```

- **Canonical source GC after parsing** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.parsed_gc_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedParsedHeapInvariant.lean). Derives source GC existence from original READ; mark and copied-tree capacity remain scalar bounds.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedParsedHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.parsed_gc_exists
  ```

- **Costed original READ heap shape** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.costed_parsed_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedParsedHeapInvariant.lean). Erases the original READ cost derivation and derives post-READ heap shape.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedParsedHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.costed_parsed_heap
  ```

- **Association lookup liveness** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.assoc_live`](wasm-interpreter-proof/SectorLispWasm/RepairedBindingHeapInvariant.lean). Requires initial HeapInvariant; returned liveness is derived.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedBindingHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.assoc_live
  ```

- **All original Pairlis heap branches** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.pairlis_invariant`](wasm-interpreter-proof/SectorLispWasm/RepairedBindingHeapInvariant.lean). Requires initial HeapInvariant and live environment; both ordered writes, post-heap invariant and result liveness are derived.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedBindingHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.pairlis_invariant
  ```

- **Pairlis heap invariant with native14 simulation** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.pairlis_simulation_with_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedBindingHeapSimulation.lean). Combines all original Pairlis branches with current native14 execution under its explicit physical/resource duties.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedBindingHeapSimulation SectorLisp.WasmBridge.RepairedReader.SourceHeap.pairlis_simulation_with_heap
  ```

*Work aided by Muse Spark, Codex, Claude.*
