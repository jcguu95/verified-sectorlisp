## Semantics

1. ✅ **Sector Lisp evaluation, GC and I/O.** [Progress and code map](progtree/sectorlisp-semantics.md)
   We formalize the original 8086 implementation’s Lisp behavior: Eval/Evlis/Evcon/Apply, primitives, car-first garbage collection ([ABC garbage collector](https://justine.lol/sectorlisp2/)), and ordered READ/PRINT effects. The specification records results, state changes and BIOS events. **Check these specification entries:** [Lisp specification](audit.md#lisp-specification). These are definitions and source lemmas, not a proof of an executable interpreter. See [concrete evaluation](SectorLisp/AssemblyConcreteEval.lean), [car-first evaluation](SectorLisp/AssemblyCarFirstEval.lean), [READ](SectorLisp/AssemblyRead.lean) and [PRINT](SectorLisp/AssemblyPrint.lean).

2. ✅ **8086 machine execution.** [Progress and code map](progtree/8086-semantics.md)
   The [8086 model](SectorLisp/Intel8086) describes registers, memory, instruction execution and control flow, including modeled interrupt behavior. The original interpreter and the compiler’s patched runtime are concrete machine code executed within this model. Instruction and procedure proofs use explicit representation, resource and BIOS/RAM assumptions. The legacy original-interpreter central contract has the firmware defect described below; complete usable correctness is not established. **Check the model entry:** [8086 machine model](audit.md#8086-machine-model).

3. 🚧 **WebAssembly machine and runtime semantics.** [Progress and code map](progtree/wasm-semantics.md)
   We reuse pinned Iris-Wasm Lean semantics for actual instructions, memory, calls and browser host continuations. Whole shipped-module decoding, validation, deterministic initialization and browser warm-up are connected to the current binary. The new finite carried-source main theorem [`RecordConcrete.source_program`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordSourceProgram.lean) constructs the actual initialized READ31 call, intervening host/cache boundary and complete Eval22 execution through all 18 source constructors, including READ, PRINT, Pairlis and car-first GC. Read/Eval costs, recursive certificates and child resource/encoding/GC duties are derived from source execution rather than assumed. Results include common memory/state, ordered I/O and combined fuel/steps.

   Finite source execution, a root tick/heap budget, final atom/word ceilings and explicit machine/input/host/output capacities remain assumptions. The carried source refreshes atom fields at READ boundaries and decodes PRINT's raw AX word. Raw-field/failure behavior, arbitrary older metadata/mixed-GC witnesses and full original-scope correspondence remain open; complete interpreter correctness is **not established**. **Verify the main theorem and supporting entries:** [all18 source certificates and actual program](audit.md#wasm-all18-source-certificates-and-actual-program). Earlier source, memory, GC and simulation entries remain available in [audit.md](audit.md#wasm-interpreter-proofs).

## Implementations

### Compilers

1. ✅ **Our Sector Lisp → 8086 compiler, written in Lean, verified in Lean.** [Progress and code map](progtree/compiler-8086.md)

   Our [compiler](sLispCompiler) translates Sector Lisp source into native code together with a patched version of the original runtime.

   - ✅ **End-to-end correctness proof.** The theorem [`eventBiosCompleteValueCorrect`](sLispCompiler/SlispCompiler/Correctness/FullImageEventBiosCompleteValueContract.lean), with its full proof source and import chain included, establishes that, when compilation succeeds and the source evaluation satisfies the stated resource and environment contracts, the loaded program has a legal execution that produces the expected Lisp value and observable I/O, and reaches the agreed exit. This includes native code, runtime, GC, READ/PRINT and loader interfaces.
   - **Verify the main theorem:** [8086 compiler proof](audit.md#8086-compiler-proof). The complete source chain and four implementation helpers match the recovered version freshly rebuilt on remote host. This theorem concerns that exact compiler version and its stated assumptions.

2. ✅ **Our Sector Lisp → WebAssembly compiler backend, written in Lean.** [Progress and code map](progtree/compiler-wasm.md)

   The [Wasm backend](sLispCompiler/docs/wasm-backend.md) emits WebAssembly text, which is encoded to binary and executed in Wasmtime, with its own runtime for evaluation, GC, READ and PRINT.

   - ✅ **Finite validation.** Retained records show 780 program comparisons against our Lean interpreter and the original 8086 interpreter, covering 40 declared semantic rule families and 32 additional unit/CLI checks. These are finite tests, not a formal correctness proof.
   - 🚧 **Formal compiler and runtime correctness proofs.** Wasm correctness is *not established*. The 8086 correctness theorem does not establish Wasm correctness. **There is no established compiler-correctness main theorem to check for this backend.**
   - ✅ **Browser interpreter integration.** The runtime is also reused by the standalone browser interpreter below.

### Interpreters

1. 🚧 **Original Sector Lisp interpreter, written in 8086, with Lean proof work.** [Progress and code map](progtree/interpreter-8086.md)

   We start with the original [Sector Lisp interpreter](https://github.com/jart/sectorlisp), written in [8086 assembly](https://github.com/jart/sectorlisp/blob/162c845c1dc3d0ac445951b6ef5af9f660682143/sectorlisp.S). We pin its source revision and build configuration, then assemble and link it into a 512-byte binary. The exact bytes are represented by `Binary.bytes` in [Binary.lean](SectorLisp/X86/Binary.lean).

   We model the exact interpreter bytes and retain instruction, GC, READ and PRINT subproofs. The legacy central theorem requires an impossible global PRINT firmware assumption. A separate resource-bounded entry now constructs both firmware availability interfaces and CPU/service transport for an explicit initialized keyboard and IRET-only PRINT profile. Full unannotated resource/failure coverage and arbitrary physical BIOS correctness are **not established**.

   - 🚧 **Legacy conditional theorem.** [`runtime_eval_budget_semantic_first_return_refines`](SectorLisp/X86/RuntimeBudgetSemanticFirstReturnRefinement.lean) has a global `PrintObservedFirmwareEnvironment` premise. The [counterstate proof](SectorLisp/X86/FirmwareCounterstateKernelCheck.lean) shows this environment has no inhabitant: its supply condition demands successful BIOS handling even for memory with an undecodable handler. The theorem therefore cannot be instantiated for an actual interpreter execution. This is a contract defect, not a kernel inconsistency; the repaired scoped entry below replaces that firmware contract; the legacy completion claim remains withdrawn.
   - **Separate scoped proof.** [`fixed_binary_eval_from_initial_state`](SectorLisp/X86/AdmittedCompleteOriginalKernelCheck.lean) uses explicit guarded BIOS compatibility/availability, initial representation, a recursive invariant and finite resource budget. A concrete physical-firmware instance is not established. Despite the historical filename, the checker below requires the declaration to have no `sorryAx`.
   - **Constructed firmware main entries.** [`fixed_binary_eval_from_initial_state`](SectorLisp/X86/OriginalMainFirmwareKernelCheck.lean) constructs original Eval execution and source refinement; `fixed_binary_eval_every_actual_first_return` checks every actual admitted first return. Both use proved keyboard/teletype availability and transport of the same traces. Initial keyboard/vector/queue RAM compatibility, the existing IRET-only PRINT profile, machine representation, recursive invariant and finite resource budget remain explicit. A fixed-code initialization with a nonempty compatible queue proves that the firmware conditions are inhabitable. **Verify both main commands and their supporting lemmas:** [constructed firmware and main entries](audit.md#original-8086-constructed-firmware-and-main-entries).
   - **Concrete keyboard handler progress.** The fixed binary’s INT98, 25 actual handler instructions and IRET now have a constructed **27-step keyboard call**, with the key read from call-entry RAM, queue update, complete keyboard ABI and `GetTokenKeyboardPost`. Loaded vector/handler, stack/segment bounds, AH=0 and initial queue/RAM compatibility are explicit. The combined transport is proved for the explicit profile below; full unannotated resource/failure coverage remains open. **Verify the main entries:** [actual keyboard service and return](audit.md#original-8086-actual-keyboard-service-and-return).
   - **Guarded keyboard availability.** The existing original-main keyboard witness is now constructed from actual INT/body/IRET behavior, complete ABI, queue service and protected memory. Its guarded availability interface follows from loaded firmware/vector and current queue-head RAM compatibility. [Verify these entries](audit.md#original-8086-protected-memory-and-guarded-keyboard-availability). The constructed main entries below discharge CPU/service transport for the explicit combined firmware profile.
   - **Following keyboard calls.** The actual27-step admitted keyboard call now retains loaded firmware and RAM compatibility for the whole remaining queue; the private cursor advances by2, including16-bit wraparound. [Verify these entries](audit.md#original-8086-keyboard-queue-preservation). Initial physical/RAM/layout conditions are explicit; the constructed main entries below retain the same admitted calls for the explicit combined firmware profile.
   - **Verify both entries:** [Original 8086 interpreter proofs](audit.md#original-8086-interpreter-proofs). The legacy central completion claim remains withdrawn; its old import chain also has known build failures and is not presented as a passing check.

2. ✅ **Our Sector Lisp interpreter, written in Lean.** [Progress and code map](progtree/interpreter-lean.md)

   The independent [sLispInterpreter](sLispInterpreter) evaluates source directly, with a REPL, dynamic bindings, GC, READ and PRINT; it uses neither the compiler nor a CPU simulator.

   - ✅ **Finite validation.** Comparisons against the original 8086 implementation have passed. These tests are not a formal correctness proof.
   - 🚧 **Formal correctness proof.** Correctness of the executable interpreter against the formal evaluation relation is *not established*. **No established main correctness theorem is available.**
   - ✅ **Limited reference interpreter.** The compiler also contains [SourceEval](sLispCompiler/SlispCompiler/SourceEval.lean) for a limited subset.
     - 🚧 **Formal correctness proof.** A theorem connecting this executable reference evaluator to the formal evaluation relation is *not established*. **No established main correctness theorem is available.**

3. ✅ **Our Sector Lisp interpreter, written in WebAssembly.** [Progress and code map](progtree/interpreter-wasm.md)

   The [browser interpreter](sLispCompiler/browser-interpreter/README.md) reads and evaluates Sector Lisp source directly in the browser. It reuses `runtime-core.wat` and `runtime-io.wat` for evaluation, primitives, car-first GC, READ and PRINT. It does not require running the Lean compiler in the browser.

   - ✅ **Standalone demo.** [Try it in your browser](https://jcguu95.github.io/verified-sectorlisp/). A single HTML file embeds the interpreter and its Worker, with editable source, separate READ input, examples, Run, Stop and Reset. It requires no extension or external script.
   - ✅ **Examples.** The demo includes an indented metacircular evaluator, Church numerals with addition and multiplication, symbolic differentiation, and tree/list operations.
   - ✅ **Finite validation.** All 780 sealed runtime cases and 733 direct-text cases pass, covering all 40 declared runtime rule families. Additional host/resource, packaged Worker and UI logic tests pass. These are finite tests, not a formal correctness proof.
   - ✅ **Chrome interaction check.** Four advanced examples, Canvas drawing pass in headless Chrome with the demo HTML loaded in memory.
   - ✅ **GitHub Pages deployment.** The updated demo is published at [GitHub Pages](https://jcguu95.github.io/verified-sectorlisp/), with a successful deployment workflow.
   - 🚧 **Formal interpreter correctness proof.** The finite carried-source [`source_program`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordSourceProgram.lean) now constructs actual READ31 and full all18 Eval22 execution, with derived costs/certificates, memory/state and ordered I/O. Finite source/resource/host assumptions are explicit. Raw-field/failure and full original-scope correctness remain open. **Check the main theorem and its supporting one-liners:** [all18 source certificates and actual program](audit.md#wasm-all18-source-certificates-and-actual-program). These are the same results referenced in Semantics. The actual failed `require(0, code, detail)` call is also proved to reach abort4 and have no normal continuation; [verify the failure entries](audit.md#wasm-abort-and-failed-require-execution). Zero-fuel tick/Eval22 (including the actual restored initialized store) and invalid raw-pointer decoder calls now have complete terminal execution proofs; [verify these entries](audit.md#wasm-zero-fuel-and-invalid-pointer-execution). The actual ensure7 memory-growth failure path, including the restored initialized store, also reaches terminal abort4; [verify the growth-failure entries](audit.md#wasm-memory-growth-failure-execution). Failed host observations now retain output/event appends and earlier mutation writes, with actual import-call execution and unchanged normal replies; [verify the host-failure entries](audit.md#wasm-failed-host-observations). Full alloc12 capacity failure now retains its one-tick fuel/step update and unchanged heap count/memory, including configured zero capacity from the restored initialized store; [verify the allocator-failure entries](audit.md#wasm-allocator-capacity-failure). Atomic address field-span overflow now reaches terminal abort before either field load, including the actual initialized addr9 call with unchanged store/caller/world; [verify the atomic-address entries](audit.md#wasm-atomic-address-failure). Remaining guard triggers and final failure-path integration remain open.

## Verify the claims

[audit.md](audit.md) lists all **452 proof and specification entry checks**, grouped to match the sections above, with exact source links, assumptions and `lean` one-liners. Every listed command was rechecked on remote host with the pinned project toolchain. Specification definitions and partial proofs are labeled explicitly; the unfinished correctness claims remain open.

Historical evidence and the original Git history are preserved in the [verification archive](docs/verification-archive.md). Generated evidence is ignored and excluded from the cleaned Git history; proof sources, runtime artifacts and exact dependency pins remain in the repository.

*Work aided by Muse Spark, Codex, Claude.*


The original 8086 main theorem now constructs its firmware execution and ABI under the explicit combined keyboard/IRET-only PRINT profile. Whole-queue RAM compatibility supplies repeated keyboard availability. [Check the concrete firmware and main entries](audit.md#original-8086-constructed-firmware-and-main-entries). Initial machine representation, recursive invariants and finite resources remain explicit; arbitrary physical BIOS and unannotated failure behavior are not established.

The slim native regression suite passed all 256 differential checks and its layout/capacity boundary tests on remote host (Lean 4.35.0-rc3). Its tested compiler/runtime and test sources are unchanged by these proof-only updates. These tests are separate from the Lean correctness claims above.
