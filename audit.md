# Audit: README proof and specification claims

The groups below correspond directly to the Semantics and Implementations items in [README.md](README.md). Every check runs from the repository root with the standard elan installation. The [Lean checker](scripts/CheckProof.lean) selects the project's committed toolchain, prepares the module with Lake, rechecks its actual source, and prints the selected declaration's type and axioms. It rejects `sorryAx` and nonstandard axioms without changing kernel checking. Unchanged dependencies can reuse Lake artifacts; the entry source is always rechecked. A passing check verifies the stated theorem, not the satisfiability of its assumptions or a broader completion claim.

Specification definitions are labeled as such. Finite tests, a working implementation, examples, browser checks and Pages deployment are not Lean correctness theorems. The unfinished WASM compiler, Lean interpreter, limited SourceEval and complete WASM interpreter correctness claims have no established final theorem to list.

### Lisp specification

- **Original Lisp evaluation relation** — [`SectorLisp.AssemblyLisp.CarFirst.Eval`](SectorLisp/AssemblyCarFirstEval.lean). Formal specification definition; this is not an executable-interpreter correctness claim.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.AssemblyCarFirstEval SectorLisp.AssemblyLisp.CarFirst.Eval
  ```

- **Original READ relation** — [`SectorLisp.AssemblyReader.Read`](SectorLisp/AssemblyRead.lean). Formal specification definition.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.AssemblyRead SectorLisp.AssemblyReader.Read
  ```

- **Original PRINT relation** — [`SectorLisp.AssemblyPrinter.PrintObject`](SectorLisp/AssemblyPrint.lean). Formal specification definition.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.AssemblyPrint SectorLisp.AssemblyPrinter.PrintObject
  ```

- **Original Evlis relation** — [`SectorLisp.AssemblyLisp.CarFirst.Evlis`](SectorLisp/AssemblyCarFirstEval.lean). Specification definition, not an executable correctness theorem.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.AssemblyCarFirstEval SectorLisp.AssemblyLisp.CarFirst.Evlis
  ```

- **Original Evcon relation** — [`SectorLisp.AssemblyLisp.CarFirst.Evcon`](SectorLisp/AssemblyCarFirstEval.lean). Specification definition, not an executable correctness theorem.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.AssemblyCarFirstEval SectorLisp.AssemblyLisp.CarFirst.Evcon
  ```

- **Original Apply relation** — [`SectorLisp.AssemblyLisp.CarFirst.Apply`](SectorLisp/AssemblyCarFirstEval.lean). Specification definition, not an executable correctness theorem.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.AssemblyCarFirstEval SectorLisp.AssemblyLisp.CarFirst.Apply
  ```

- **Original car-first GC relation** — [`SectorLisp.AssemblyLisp.CarFirstHeapCollect`](SectorLisp/AssemblyCarFirstGc.lean). Specification definition of exact car-first collection.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.AssemblyCarFirstGc SectorLisp.AssemblyLisp.CarFirstHeapCollect
  ```

- **Car-first GC refines the logical collection relation** — [`SectorLisp.AssemblyLisp.car_first_heap_collect_erases`](SectorLisp/AssemblyCarFirstGc.lean). Every car-first source collection is a permitted logical collection; no machine run is asserted.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.AssemblyCarFirstGc SectorLisp.AssemblyLisp.car_first_heap_collect_erases
  ```

- **Original PRINT preserves its source state frame** — [`SectorLisp.AssemblyPrinter.print_builtin_frame`](SectorLisp/AssemblyPrint.lean). Finite typed PRINT changes only the teletype history; raw returned AX is not forced to NIL.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.AssemblyPrint SectorLisp.AssemblyPrinter.print_builtin_frame
  ```

### 8086 machine model

- **8086 step relation** — [`SectorLisp.X86.ArchitectureCore.Step`](SectorLisp/X86/ArchitectureCore.lean). Formal machine-step definition; physical hardware correctness is not asserted.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.ArchitectureCore SectorLisp.X86.ArchitectureCore.Step
  ```

### 8086 compiler proof

- **8086 compiler complete value contract** — [`SlispCompiler.Correctness.eventBiosCompleteValueCorrect`](sLispCompiler/SlispCompiler/Correctness/FullImageEventBiosCompleteValueContract.lean). Successful compilation, specified source evaluation and explicit finite resource/environment contracts imply actual modeled execution, represented AX/RAM value and ordered BIOS events. This exact implementation and complete source import chain are included.

  ```sh
  lean --run scripts/CheckProof.lean sLispCompiler SlispCompiler.Correctness.FullImageEventBiosCompleteValueContract SlispCompiler.Correctness.eventBiosCompleteValueCorrect
  ```

### Original 8086 interpreter proofs

- **Refutation of the legacy global PRINT environment** — [`SectorLisp.X86.FirmwareCounterstate.print_observed_environment_unavailable`](SectorLisp/X86/FirmwareCounterstateKernelCheck.lean). This proves the old central premise impossible. It does not prove interpreter correctness.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.FirmwareCounterstateKernelCheck SectorLisp.X86.FirmwareCounterstate.print_observed_environment_unavailable
  ```

- **Original 8086 interpreter scoped entry** — [`SectorLisp.X86.FixedBinaryResourceCorrectnessCurrentDraft.fixed_binary_eval_from_initial_state`](SectorLisp/X86/AdmittedCompleteOriginalKernelCheck.lean). Conditional on explicit guarded BIOS compatibility/availability, initial-state representation, recursive invariant and finite resource budget. A concrete physical-firmware instance is not established; the broken legacy central theorem remains withdrawn.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.AdmittedCompleteOriginalKernelCheck SectorLisp.X86.FixedBinaryResourceCorrectnessCurrentDraft.fixed_binary_eval_from_initial_state
  ```

### WASM interpreter proofs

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

- **Validation of the decoded shipped module** — [`SectorLisp.WasmBridge.RepairedDecodedModule.validated`](wasm-interpreter-proof/SectorLispWasm/RepairedDecodedModule.lean). The actual decoded current binary passes executable module validation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedDecodedModule SectorLisp.WasmBridge.RepairedDecodedModule.validated
  ```

- **Typing of the decoded shipped module** — [`SectorLisp.WasmBridge.RepairedDecodedModule.typed`](wasm-interpreter-proof/SectorLispWasm/RepairedDecodedModule.lean). The same decoded module has declarative module typing; this is not interpreter correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedDecodedModule SectorLisp.WasmBridge.RepairedDecodedModule.typed
  ```

- **Current browser constructor warm-up** — [`SectorLisp.WasmBridge.RepairedReader.BrowserWarmup.native_run`](wasm-interpreter-proof/SectorLispWasm/RepairedBrowserWarmup.lean). Actual native36 execution under the explicit accepted options and host bounds; no general JavaScript correctness theorem is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedBrowserWarmup SectorLisp.WasmBridge.RepairedReader.BrowserWarmup.native_run
  ```

- **Initial original source and memory representation** — [`SectorLisp.WasmBridge.InitialSource.initial_representation`](wasm-interpreter-proof/SectorLispWasm/InitialSource.lean). Connects the actual empty source heap, partial atomic domain and initial READ memory; every-node preservation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InitialSource SectorLisp.WasmBridge.InitialSource.initial_representation
  ```

- **Initialized finite READ** — [`SectorLisp.WasmBridge.RepairedReader.ParsedProgram.initialized_read_named`](wasm-interpreter-proof/SectorLispWasm/RepairedParsedRead.lean). Actual initialized parsing and named evaluator boundary, including memory growth, under finite input, representation and resource bounds.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedParsedRead SectorLisp.WasmBridge.RepairedReader.ParsedProgram.initialized_read_named
  ```

- **Complete native31 READ with its real reset** — [`SectorLisp.WasmBridge.RepairedReader.read_value_reset_simulation`](wasm-interpreter-proof/SectorLispWasm/RepairedReadValueResetCorrect.lean). Every finite original READ from the raw-byte boundary constructs actual native31 execution under the stated physical and finite-resource duties.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadValueResetCorrect SectorLisp.WasmBridge.RepairedReader.read_value_reset_simulation
  ```

- **All finite READ object branches** — [`SectorLisp.WasmBridge.RepairedReader.read_object_simulation`](wasm-interpreter-proof/SectorLispWasm/RepairedReadMutualCorrect.lean). Mutual induction discharges recursive native reader children; explicit physical representation and sufficient resources remain premises.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadMutualCorrect SectorLisp.WasmBridge.RepairedReader.read_object_simulation
  ```

- **All finite READ list branches** — [`SectorLisp.WasmBridge.RepairedReader.read_list_simulation`](wasm-interpreter-proof/SectorLispWasm/RepairedReadMutualCorrect.lean). Mutual induction discharges recursive native reader children; explicit physical representation and sufficient resources remain premises.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadMutualCorrect SectorLisp.WasmBridge.RepairedReader.read_list_simulation
  ```

- **Source-certified Eval simulation** — [`SectorLisp.WasmBridge.RepairedReader.certified_eval_correctness`](wasm-interpreter-proof/SectorLispWasm/RepairedCertifiedCorrectness.lean). A CertifiedEvalCost source certificate implies the original relation and actual caller execution. Certificate existence, complete annotations and general mixed-GC compatibility remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCertifiedCorrectness SectorLisp.WasmBridge.RepairedReader.certified_eval_correctness
  ```

- **Source-certified Evlis simulation** — [`SectorLisp.WasmBridge.RepairedReader.certified_evlis_correctness`](wasm-interpreter-proof/SectorLispWasm/RepairedCertifiedCorrectness.lean). A CertifiedEvlisCost source certificate implies the original relation and actual caller execution. Certificate existence, complete annotations and general mixed-GC compatibility remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCertifiedCorrectness SectorLisp.WasmBridge.RepairedReader.certified_evlis_correctness
  ```

- **Source-certified Evcon simulation** — [`SectorLisp.WasmBridge.RepairedReader.certified_evcon_correctness`](wasm-interpreter-proof/SectorLispWasm/RepairedCertifiedCorrectness.lean). A CertifiedEvconCost source certificate implies the original relation and actual caller execution. Certificate existence, complete annotations and general mixed-GC compatibility remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCertifiedCorrectness SectorLisp.WasmBridge.RepairedReader.certified_evcon_correctness
  ```

- **Source-certified Apply simulation** — [`SectorLisp.WasmBridge.RepairedReader.certified_apply_correctness`](wasm-interpreter-proof/SectorLispWasm/RepairedCertifiedCorrectness.lean). A CertifiedApplyCost source certificate implies the original relation and actual caller execution. Certificate existence, complete annotations and general mixed-GC compatibility remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCertifiedCorrectness SectorLisp.WasmBridge.RepairedReader.certified_apply_correctness
  ```

- **All original read reader heap branches** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_invariant`](wasm-interpreter-proof/SectorLispWasm/RepairedReadHeapInvariant.lean). Every finite source derivation preserves the full heap, old cells and monotone frontier, and returns a live pointer; no machine execution is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_invariant
  ```

- **All original object reader heap branches** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.object_invariant`](wasm-interpreter-proof/SectorLispWasm/RepairedReadHeapInvariant.lean). Every finite source derivation preserves the full heap, old cells and monotone frontier, and returns a live pointer; no machine execution is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.object_invariant
  ```

- **All original list reader heap branches** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.list_invariant`](wasm-interpreter-proof/SectorLispWasm/RepairedReadHeapInvariant.lean). Every finite source derivation preserves the full heap, old cells and monotone frontier, and returns a live pointer; no machine execution is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.list_invariant
  ```

- **Canonical ordinary-application GC certificate** — [`SectorLisp.WasmBridge.RepairedReader.CanonicalGc.application_certificate`](wasm-interpreter-proof/SectorLispWasm/RepairedApplicationCertificate.lean). Derives an application GC certificate from represented source heap and explicit copied-tree space bounds; general evaluator certificate completeness is not established.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedApplicationCertificate SectorLisp.WasmBridge.RepairedReader.CanonicalGc.application_certificate
  ```

### Toolchains and dependencies

The root and 8086 compiler projects pin Lean **4.35.0-rc3**; the WASM proof project pins Lean **4.36.0**. The one-liners select those pins explicitly through elan. A first check may build a substantial import chain; later checks reuse unchanged dependencies and recheck the entry source.

Dependency URLs and exact revisions are recorded in [wasm-interpreter-proof/lakefile.toml](wasm-interpreter-proof/lakefile.toml): Iris-Wasm, Iris, ctrees, Batteries and Qq. The root and compiler project configurations are [lakefile.toml](lakefile.toml) and [sLispCompiler/lakefile.toml](sLispCompiler/lakefile.toml). The checker neither adds dependencies nor changes their versions. Historical evidence and the original Git history are preserved in the [verification archive](docs/verification-archive.md).

*Work aided by Muse Spark, Codex, Claude.*
