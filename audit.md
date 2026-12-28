# Audit: README proof and specification claims

The groups below correspond directly to the Semantics and Implementations items in [README.md](README.md). Every check runs from the repository root with the standard elan installation. The [Lean checker](scripts/CheckProof.lean) selects the project's committed toolchain, prepares the module with Lake, rechecks its actual source, and prints the selected declaration's type and axioms. It rejects `sorryAx` and nonstandard axioms without changing kernel checking. Unchanged dependencies can reuse Lake artifacts; the entry source is always rechecked. A passing check verifies the stated theorem, not the satisfiability of its assumptions or a broader completion claim.

Specification definitions are labeled as such. Finite tests, a working implementation, examples, browser checks and Pages deployment are not Lean correctness theorems. The unfinished WASM compiler, Lean interpreter, limited SourceEval and complete WASM interpreter correctness claims have no established final theorem to list.

### Current README theorem entries

These are the three theorem entries linked directly from the main README. Run them from the repository root with the committed Lean toolchain:

```sh
lean --run scripts/CheckProof.lean sLispCompiler SlispCompiler.Correctness.CompilerCorrect SlispCompiler.Correctness.ReadableCompiler.compiler_correct
lean --run scripts/CheckProof.lean root SectorLisp.X86.OriginalInterpreterEvalCorrect SectorLisp.X86.OriginalInterpreter.original_interpreter_eval_correct
lean --run scripts/CheckProof.lean root SectorLisp.X86.OriginalInterpreterGcCorrect SectorLisp.X86.OriginalInterpreter.original_interpreter_gc_correct
```

The older entries below document additional scoped contracts and historical development.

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

- **Constructed firmware: fixed_binary_eval_from_initial_state** — [`SectorLisp.X86.FixedBinaryConcreteFirmware.fixed_binary_eval_from_initial_state`](SectorLisp/X86/OriginalMainFirmwareKernelCheck.lean). Construct a complete original Eval machine execution and source refinement using proved firmware transport and both availability interfaces. Initial physical/RAM compatibility, machine representation, recursive invariant and finite resource budget remain explicit. The IRET-only PRINT profile is not an arbitrary physical BIOS claim.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.OriginalMainFirmwareKernelCheck SectorLisp.X86.FixedBinaryConcreteFirmware.fixed_binary_eval_from_initial_state
  ```

- **Constructed firmware: fixed_binary_eval_every_actual_first_return** — [`SectorLisp.X86.FixedBinaryConcreteFirmware.fixed_binary_eval_every_actual_first_return`](SectorLisp/X86/OriginalMainFirmwareKernelCheck.lean). Every actual admitted first-return original Eval execution has the specified result, state frame and BIOS event history under the same explicit finite resources and initialized firmware profile. Generic firmware availability/transport are constructed, not premises.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.OriginalMainFirmwareKernelCheck SectorLisp.X86.FixedBinaryConcreteFirmware.fixed_binary_eval_every_actual_first_return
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

### WASM heap and source refinement

These intermediate results cover original source heaps and the existing certified actual-WASM bridge. Full interpreter correctness remains open.

- **Successful executable copying preserves the heap** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.copy_heap_invariant`](wasm-interpreter-proof/SectorLispWasm/RepairedGcHeapInvariant.lean). Successful source copying/collection and initial heap validity derive the post-heap and live root; no machine execution is claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedGcHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.copy_heap_invariant
  ```

- **Car-first GC preserves the heap and saved prefix** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.gc_heap_invariant`](wasm-interpreter-proof/SectorLispWasm/RepairedGcHeapInvariant.lean). Successful source copying/collection and initial heap validity derive the post-heap and live root; no machine execution is claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedGcHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.gc_heap_invariant
  ```

- **Native GC execution with derived heap postconditions** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.current_gc_with_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedGcHeapInvariant.lean). Successful source collection and initial heap validity derive the post-heap and live root. Native execution retains its explicit representation, fuel and space duties.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedGcHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.current_gc_with_heap
  ```

- **Initial partial atomic-map fields are atoms** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.initialized_atomic_atoms`](wasm-interpreter-proof/SectorLispWasm/RepairedPrimitiveHeapInvariant.lean). Initial heap/atomic-map properties and the stated finite primitive source semantics are explicit. This does not establish the physical domain of newly interned atoms.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrimitiveHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.initialized_atomic_atoms
  ```

- **Evaluator field loads return live pointers** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.evaluator_fetch_live`](wasm-interpreter-proof/SectorLispWasm/RepairedPrimitiveHeapInvariant.lean). Initial heap/atomic-map properties and the stated finite primitive source semantics are explicit. This does not establish the physical domain of newly interned atoms.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrimitiveHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.evaluator_fetch_live
  ```

- **Every original READ branch preserves the partial atomic map** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_atomic_fields`](wasm-interpreter-proof/SectorLispWasm/RepairedPrimitiveHeapInvariant.lean). Initial heap/atomic-map properties and the stated finite primitive source semantics are explicit. This does not establish the physical domain of newly interned atoms.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrimitiveHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_atomic_fields
  ```

- **Original READ primitive preserves the heap** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.primitive_read_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedPrimitiveHeapInvariant.lean). Initial heap/atomic-map properties and the stated finite primitive source semantics are explicit. This does not establish the physical domain of newly interned atoms.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrimitiveHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.primitive_read_heap
  ```

- **Original typed PRINT primitive preserves the heap** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.primitive_print_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedPrimitiveHeapInvariant.lean). Initial heap/atomic-map properties and the stated finite primitive source semantics are explicit. This does not establish the physical domain of newly interned atoms.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrimitiveHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.primitive_print_heap
  ```

- **Eval derives heap postconditions** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.eval_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedEvalHeapInvariant.lean). All eighteen finite car-first source constructors are covered. Initial heap validity, atomic-map fields and a live environment imply a valid post-heap, live result, saved prefix and frontier lower bound; no source certificate is required.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedEvalHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.eval_heap
  ```

- **Evlis derives heap postconditions** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.evlis_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedEvalHeapInvariant.lean). All eighteen finite car-first source constructors are covered. Initial heap validity, atomic-map fields and a live environment imply a valid post-heap, live result, saved prefix and frontier lower bound; no source certificate is required.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedEvalHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.evlis_heap
  ```

- **Evcon derives heap postconditions** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.evcon_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedEvalHeapInvariant.lean). All eighteen finite car-first source constructors are covered. Initial heap validity, atomic-map fields and a live environment imply a valid post-heap, live result, saved prefix and frontier lower bound; no source certificate is required.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedEvalHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.evcon_heap
  ```

- **Apply derives heap postconditions** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.apply_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedEvalHeapInvariant.lean). All eighteen finite car-first source constructors are covered. Initial heap validity, atomic-map fields and a live environment imply a valid post-heap, live result, saved prefix and frontier lower bound; no source certificate is required.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedEvalHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.apply_heap
  ```

- **Outer READ supplies evaluator heap and atomic properties** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.parsed_evaluator_invariants`](wasm-interpreter-proof/SectorLispWasm/RepairedParsedEvalHeap.lean). Actual original outer READ and the source reset boundary derive initial invariants. Subsequent finite car-first source Eval and copying-space bounds are explicit where needed; no extra browser GC call is inserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedParsedEvalHeap SectorLisp.WasmBridge.RepairedReader.SourceHeap.parsed_evaluator_invariants
  ```

- **Parsed original Eval derives a finite returned tree** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.parsed_eval_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedParsedEvalHeap.lean). Actual original outer READ and the source reset boundary derive initial invariants. Subsequent finite car-first source Eval and copying-space bounds are explicit where needed; no extra browser GC call is inserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedParsedEvalHeap SectorLisp.WasmBridge.RepairedReader.SourceHeap.parsed_eval_heap
  ```

- **Parsed original Eval supplies canonical collection certificates** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.parsed_eval_gc_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedParsedEvalHeap.lean). Actual original outer READ and the source reset boundary derive initial invariants. Subsequent finite car-first source Eval and copying-space bounds are explicit where needed; no extra browser GC call is inserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedParsedEvalHeap SectorLisp.WasmBridge.RepairedReader.SourceHeap.parsed_eval_gc_exists
  ```

- **Certified Eval implies the executable car-first source relation** — [`SectorLisp.WasmBridge.certified_eval_car_first`](wasm-interpreter-proof/SectorLispWasm/RepairedCertifiedCarFirst.lean). The same source certificate consumed by actual-WASM simulation implies exact car-first states/results/events using its existing GC compatibility. No arbitrary mixed-GC equivalence or certificate completeness is claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCertifiedCarFirst SectorLisp.WasmBridge.certified_eval_car_first
  ```

- **Certified Evlis implies the executable car-first source relation** — [`SectorLisp.WasmBridge.certified_evlis_car_first`](wasm-interpreter-proof/SectorLispWasm/RepairedCertifiedCarFirst.lean). The same source certificate consumed by actual-WASM simulation implies exact car-first states/results/events using its existing GC compatibility. No arbitrary mixed-GC equivalence or certificate completeness is claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCertifiedCarFirst SectorLisp.WasmBridge.certified_evlis_car_first
  ```

- **Certified Evcon implies the executable car-first source relation** — [`SectorLisp.WasmBridge.certified_evcon_car_first`](wasm-interpreter-proof/SectorLispWasm/RepairedCertifiedCarFirst.lean). The same source certificate consumed by actual-WASM simulation implies exact car-first states/results/events using its existing GC compatibility. No arbitrary mixed-GC equivalence or certificate completeness is claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCertifiedCarFirst SectorLisp.WasmBridge.certified_evcon_car_first
  ```

- **Certified Apply implies the executable car-first source relation** — [`SectorLisp.WasmBridge.certified_apply_car_first`](wasm-interpreter-proof/SectorLispWasm/RepairedCertifiedCarFirst.lean). The same source certificate consumed by actual-WASM simulation implies exact car-first states/results/events using its existing GC compatibility. No arbitrary mixed-GC equivalence or certificate completeness is claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCertifiedCarFirst SectorLisp.WasmBridge.certified_apply_car_first
  ```

- **Certified Eval derives heap postconditions** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.certified_eval_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedCertifiedHeapInvariant.lean). The existing source certificate plus initial heap/atomic-map/live-environment properties derive the full source post-heap. No post-state, finite-result-tree or child-machine oracle is supplied.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCertifiedHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.certified_eval_heap
  ```

- **Certified Evlis derives heap postconditions** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.certified_evlis_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedCertifiedHeapInvariant.lean). The existing source certificate plus initial heap/atomic-map/live-environment properties derive the full source post-heap. No post-state, finite-result-tree or child-machine oracle is supplied.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCertifiedHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.certified_evlis_heap
  ```

- **Certified Evcon derives heap postconditions** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.certified_evcon_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedCertifiedHeapInvariant.lean). The existing source certificate plus initial heap/atomic-map/live-environment properties derive the full source post-heap. No post-state, finite-result-tree or child-machine oracle is supplied.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCertifiedHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.certified_evcon_heap
  ```

- **Certified Apply derives heap postconditions** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.certified_apply_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedCertifiedHeapInvariant.lean). The existing source certificate plus initial heap/atomic-map/live-environment properties derive the full source post-heap. No post-state, finite-result-tree or child-machine oracle is supplied.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCertifiedHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.certified_apply_heap
  ```

- **Parsed certified Eval derives heap and a finite returned tree** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.parsed_certified_eval_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedCertifiedHeapInvariant.lean). Original initialized READ derives initial heap/atomic properties. The same explicit source certificate then derives the post-heap and finite result representation; complete machine correctness remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCertifiedHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.parsed_certified_eval_heap
  ```

- **Actual WASM Eval execution with derived source heap** — [`SectorLisp.WasmBridge.RepairedReader.certified_eval_correctness_with_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedCertifiedHeapCorrectness.lean). Combines existing actual-WASM execution with derived source heap validity, saved prefix and finite result. The source certificate, initial heap/environment and physical/resource inputs remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCertifiedHeapCorrectness SectorLisp.WasmBridge.RepairedReader.certified_eval_correctness_with_heap
  ```

- **Actual WASM Evlis execution with derived source heap** — [`SectorLisp.WasmBridge.RepairedReader.certified_evlis_correctness_with_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedCertifiedHeapCorrectness.lean). Combines existing actual-WASM execution with derived source heap validity, saved prefix and finite result. The source certificate, initial heap/environment and physical/resource inputs remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCertifiedHeapCorrectness SectorLisp.WasmBridge.RepairedReader.certified_evlis_correctness_with_heap
  ```

- **Actual WASM Evcon execution with derived source heap** — [`SectorLisp.WasmBridge.RepairedReader.certified_evcon_correctness_with_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedCertifiedHeapCorrectness.lean). Combines existing actual-WASM execution with derived source heap validity, saved prefix and finite result. The source certificate, initial heap/environment and physical/resource inputs remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCertifiedHeapCorrectness SectorLisp.WasmBridge.RepairedReader.certified_evcon_correctness_with_heap
  ```

- **Actual WASM Apply execution with derived source heap** — [`SectorLisp.WasmBridge.RepairedReader.certified_apply_correctness_with_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedCertifiedHeapCorrectness.lean). Combines existing actual-WASM execution with derived source heap validity, saved prefix and finite result. The source certificate, initial heap/environment and physical/resource inputs remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCertifiedHeapCorrectness SectorLisp.WasmBridge.RepairedReader.certified_apply_correctness_with_heap
  ```

- **Ordinary application certificate from initial heap and source children** — [`SectorLisp.WasmBridge.RepairedReader.CanonicalGc.application_certificate_from_initial_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedApplicationHeapCertificate.lean). Two child source certificates and initial heap/environment properties derive post-Apply freshness, ordering, frontier growth and the finite result tree. Only scalar copying space remains after the tree is derived; child-certificate existence remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedApplicationHeapCertificate SectorLisp.WasmBridge.RepairedReader.CanonicalGc.application_certificate_from_initial_heap
  ```

- **Parsed ordinary application certificate from source children** — [`SectorLisp.WasmBridge.RepairedReader.CanonicalGc.parsed_application_certificate`](wasm-interpreter-proof/SectorLispWasm/RepairedApplicationHeapCertificate.lean). Two child source certificates and initial heap/environment properties derive post-Apply freshness, ordering, frontier growth and the finite result tree. Only scalar copying space remains after the tree is derived; child-certificate existence remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedApplicationHeapCertificate SectorLisp.WasmBridge.RepairedReader.CanonicalGc.parsed_application_certificate
  ```

- **Every finite car-first Eval refines original source semantics** — [`SectorLisp.WasmBridge.car_first_eval_original`](wasm-interpreter-proof/SectorLispWasm/RepairedCarFirstSource.lean). All eighteen source constructors preserve exact final states, pointers and ordered I/O. No source certificate is required. Inclusion in the original mixed-order relation does not identify its other possible allocation orders.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCarFirstSource SectorLisp.WasmBridge.car_first_eval_original
  ```

- **Every finite car-first Eval has original cost annotations** — [`SectorLisp.WasmBridge.car_first_eval_cost_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedCarFirstSource.lean). Derives an original source-only tick annotation without a certified cost tree or resource premise. Named/certified annotation completeness and actual-WASM execution remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCarFirstSource SectorLisp.WasmBridge.car_first_eval_cost_exists
  ```

- **Every finite car-first Evlis refines original source semantics** — [`SectorLisp.WasmBridge.car_first_evlis_original`](wasm-interpreter-proof/SectorLispWasm/RepairedCarFirstSource.lean). All eighteen source constructors preserve exact final states, pointers and ordered I/O. No source certificate is required. Inclusion in the original mixed-order relation does not identify its other possible allocation orders.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCarFirstSource SectorLisp.WasmBridge.car_first_evlis_original
  ```

- **Every finite car-first Evlis has original cost annotations** — [`SectorLisp.WasmBridge.car_first_evlis_cost_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedCarFirstSource.lean). Derives an original source-only tick annotation without a certified cost tree or resource premise. Named/certified annotation completeness and actual-WASM execution remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCarFirstSource SectorLisp.WasmBridge.car_first_evlis_cost_exists
  ```

- **Every finite car-first Evcon refines original source semantics** — [`SectorLisp.WasmBridge.car_first_evcon_original`](wasm-interpreter-proof/SectorLispWasm/RepairedCarFirstSource.lean). All eighteen source constructors preserve exact final states, pointers and ordered I/O. No source certificate is required. Inclusion in the original mixed-order relation does not identify its other possible allocation orders.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCarFirstSource SectorLisp.WasmBridge.car_first_evcon_original
  ```

- **Every finite car-first Evcon has original cost annotations** — [`SectorLisp.WasmBridge.car_first_evcon_cost_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedCarFirstSource.lean). Derives an original source-only tick annotation without a certified cost tree or resource premise. Named/certified annotation completeness and actual-WASM execution remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCarFirstSource SectorLisp.WasmBridge.car_first_evcon_cost_exists
  ```

- **Every finite car-first Apply refines original source semantics** — [`SectorLisp.WasmBridge.car_first_apply_original`](wasm-interpreter-proof/SectorLispWasm/RepairedCarFirstSource.lean). All eighteen source constructors preserve exact final states, pointers and ordered I/O. No source certificate is required. Inclusion in the original mixed-order relation does not identify its other possible allocation orders.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCarFirstSource SectorLisp.WasmBridge.car_first_apply_original
  ```

- **Every finite car-first Apply has original cost annotations** — [`SectorLisp.WasmBridge.car_first_apply_cost_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedCarFirstSource.lean). Derives an original source-only tick annotation without a certified cost tree or resource premise. Named/certified annotation completeness and actual-WASM execution remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCarFirstSource SectorLisp.WasmBridge.car_first_apply_cost_exists
  ```

- **Finite original READ constructs its named cost** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.named_read_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedPrimitiveCertificateExistence.lean). Actual finite original READ and the existing metadata boundary construct the exact before/after named cost; no annotated primitive or source certificate is an input.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrimitiveCertificateExistence SectorLisp.WasmBridge.RepairedReader.SourceHeap.named_read_exists
  ```

- **Finite original PRINT constructs its named cost** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.named_print_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedPrimitiveCertificateExistence.lean). Actual finite typed PRINT and its existing spelling metadata construct the exact named cost and raw result; no annotated primitive or source certificate is an input.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrimitiveCertificateExistence SectorLisp.WasmBridge.RepairedReader.SourceHeap.named_print_exists
  ```

- **Original READ constructs a primitive Apply certificate** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_certificate_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedPrimitiveCertificateExistence.lean). Finite original READ, the actual argument load, existing metadata and scalar final heap/name capacities construct the primitive certificate; no named cost or certified child is supplied.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrimitiveCertificateExistence SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_certificate_exists
  ```

- **Original PRINT constructs a primitive Apply certificate** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.print_certificate_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedPrimitiveCertificateExistence.lean). Finite typed original PRINT, actual argument load, existing spelling metadata and initial heap/name/frontier bounds construct the primitive certificate. Post-heap capacity follows from the exact source frame.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrimitiveCertificateExistence SectorLisp.WasmBridge.RepairedReader.SourceHeap.print_certificate_exists
  ```

### WASM exact GC capacity

These results replace the conservative full-tree copying bound in the shared source GC certificate and both existing mutual simulations. Complete interpreter correctness remains open.

- **Complete copier execution with exact peak capacity** — [`SectorLisp.WasmBridge.copy_correct_source_peak_budget`](wasm-interpreter-proof/SectorLispWasm/CopySourcePeakBudget.lean). Constructs all native15 children and allocations for a successful original source copy using its exact peak frontier and tick budget. Uncopied old subtrees need no extra capacity; representation and physical state remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.CopySourcePeakBudget SectorLisp.WasmBridge.copy_correct_source_peak_budget
  ```

- **Complete GC body with exact peak capacity** — [`SectorLisp.WasmBridge.collect_body_source_peak_budget`](wasm-interpreter-proof/SectorLispWasm/CollectSourcePeakBudget.lean). Constructs copying, compaction and return using the original successful copy peak and exact source ticks. No future machine result or conservative full-tree space is supplied.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.CollectSourcePeakBudget SectorLisp.WasmBridge.collect_body_source_peak_budget
  ```

- **Complete native16 invocation with exact peak capacity** — [`SectorLisp.WasmBridge.collect_source_peak_budget`](wasm-interpreter-proof/SectorLispWasm/CollectSourcePeakBudget.lean). Constructs the full GC caller invocation and return under the exact successful source-copy peak, physical state, binding and tick budget.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.CollectSourcePeakBudget SectorLisp.WasmBridge.collect_source_peak_budget
  ```

- **Current GC restores evaluator state with exact peak capacity** — [`SectorLisp.WasmBridge.RepairedReader.collect_source_peak_simulation`](wasm-interpreter-proof/SectorLispWasm/RepairedCollectorPeakSimulation.lean). The original car-first collection and cost construct the current native16 run and full evaluator state. Capacity is source frontier plus compacted growth, equal to the staging-copy peak; no full-tree capacity is required.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCollectorPeakSimulation SectorLisp.WasmBridge.RepairedReader.collect_source_peak_simulation
  ```

- **Original application constructs its exact-peak source certificate** — [`SectorLisp.WasmBridge.RepairedReader.CanonicalGc.application_certificate_of_source_collection`](wasm-interpreter-proof/SectorLispWasm/RepairedApplicationPeakCertificate.lean). Two child certificates, initial heap/environment validity, original car-first source collection and exact scalar peak derive the parent certificate, GC ticks and source heap result. Neither a parent certificate nor a machine successor is supplied.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedApplicationPeakCertificate SectorLisp.WasmBridge.RepairedReader.CanonicalGc.application_certificate_of_source_collection
  ```

- **Parsed original application constructs its exact-peak certificate** — [`SectorLisp.WasmBridge.RepairedReader.CanonicalGc.parsed_application_certificate_of_source_collection`](wasm-interpreter-proof/SectorLispWasm/RepairedApplicationPeakCertificate.lean). Initialized original READ and the source reset supply the initial heap/atomic properties. Child certificates, original source collection and scalar peak construct the parent certificate; complete interpreter correctness remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedApplicationPeakCertificate SectorLisp.WasmBridge.RepairedReader.CanonicalGc.parsed_application_certificate_of_source_collection
  ```


## WASM intern and READ field memory

These representation results derive current atom-region bytes from the actual ordered original READ records and the proved initialized zero suffix. They retain the full native31 execution. The refreshed field map is explicit; replacing the frozen map in the original READ source transition, whole-scope certificate existence, cell-valued/invalid raw fields and remaining resource/failure behavior are still open.

- **Exact complete intern byte update** — [`SectorLisp.WasmBridge.intern_created_view`](wasm-interpreter-proof/SectorLispWasm/InternAtomicView.lean). Exact source records/byte representation and stated finite layout/resource bounds remain explicit; this is not complete interpreter correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InternAtomicView SectorLisp.WasmBridge.intern_created_view
  ```

- **Current byte-view atomic field domain** — [`SectorLisp.WasmBridge.view_atomic_fields_iff`](wasm-interpreter-proof/SectorLispWasm/InternAtomicView.lean). Exact source records/byte representation and stated finite layout/resource bounds remain explicit; this is not complete interpreter correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InternAtomicView SectorLisp.WasmBridge.view_atomic_fields_iff
  ```

- **Current byte-view field memory** — [`SectorLisp.WasmBridge.view_atomic_fields_stored`](wasm-interpreter-proof/SectorLispWasm/InternAtomicView.lean). Exact source records/byte representation and stated finite layout/resource bounds remain explicit; this is not complete interpreter correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InternAtomicView SectorLisp.WasmBridge.view_atomic_fields_stored
  ```

- **Created-name physical field loads** — [`SectorLisp.WasmBridge.intern_created_atomic_fields`](wasm-interpreter-proof/SectorLispWasm/InternAtomicView.lean). Exact source records/byte representation and stated finite layout/resource bounds remain explicit; this is not complete interpreter correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InternAtomicView SectorLisp.WasmBridge.intern_created_atomic_fields
  ```

- **Full evaluator memory after intern creation** — [`SectorLisp.WasmBridge.EvalMemory.afterInternView`](wasm-interpreter-proof/SectorLispWasm/InternAtomicView.lean). Exact source records/byte representation and stated finite layout/resource bounds remain explicit; this is not complete interpreter correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InternAtomicView SectorLisp.WasmBridge.EvalMemory.afterInternView
  ```

- **Both complete intern lookup outcomes** — [`SectorLisp.WasmBridge.intern_result_view`](wasm-interpreter-proof/SectorLispWasm/InternAtomicView.lean). Exact source records/byte representation and stated finite layout/resource bounds remain explicit; this is not complete interpreter correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InternAtomicView SectorLisp.WasmBridge.intern_result_view
  ```

- **Full evaluator memory after either intern outcome** — [`SectorLisp.WasmBridge.EvalMemory.afterInternResultView`](wasm-interpreter-proof/SectorLispWasm/InternAtomicView.lean). Exact source records/byte representation and stated finite layout/resource bounds remain explicit; this is not complete interpreter correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InternAtomicView SectorLisp.WasmBridge.EvalMemory.afterInternResultView
  ```

- **All contiguous original record bytes** — [`SectorLisp.WasmBridge.InternDynamicStored.byte_view`](wasm-interpreter-proof/SectorLispWasm/RepairedReadAtomicView.lean). Exact source records/byte representation and stated finite layout/resource bounds remain explicit; this is not complete interpreter correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadAtomicView SectorLisp.WasmBridge.InternDynamicStored.byte_view
  ```

- **Original record view zero suffix** — [`SectorLisp.WasmBridge.InternDynamicStored.byte_above`](wasm-interpreter-proof/SectorLispWasm/RepairedReadAtomicView.lean). Exact source records/byte representation and stated finite layout/resource bounds remain explicit; this is not complete interpreter correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadAtomicView SectorLisp.WasmBridge.InternDynamicStored.byte_above
  ```

- **Complete READ atom-region byte view** — [`SectorLisp.WasmBridge.RepairedReader.ReadMemory.atom_bytes`](wasm-interpreter-proof/SectorLispWasm/RepairedReadAtomicView.lean). Exact source records/byte representation and stated finite layout/resource bounds remain explicit; this is not complete interpreter correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadAtomicView SectorLisp.WasmBridge.RepairedReader.ReadMemory.atom_bytes
  ```

- **Reader source records determine physical atom bytes** — [`SectorLisp.WasmBridge.RepairedReader.ReaderMemory.atom_bytes`](wasm-interpreter-proof/SectorLispWasm/RepairedReadAtomicView.lean). Exact source records/byte representation and stated finite layout/resource bounds remain explicit; this is not complete interpreter correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadAtomicView SectorLisp.WasmBridge.RepairedReader.ReaderMemory.atom_bytes
  ```

- **Reader records derive full evaluator field memory** — [`SectorLisp.WasmBridge.RepairedReader.ReaderMemory.eval_memory_from_records`](wasm-interpreter-proof/SectorLispWasm/RepairedReadAtomicView.lean). Exact source records/byte representation and stated finite layout/resource bounds remain explicit; this is not complete interpreter correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadAtomicView SectorLisp.WasmBridge.RepairedReader.ReaderMemory.eval_memory_from_records
  ```

- **Complete native31 with refreshed evaluator field memory** — [`SectorLisp.WasmBridge.RepairedReader.evaluator_read_record_memory_correct`](wasm-interpreter-proof/SectorLispWasm/RepairedReadAtomicView.lean). Exact source records/byte representation and stated finite layout/resource bounds remain explicit; this is not complete interpreter correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadAtomicView SectorLisp.WasmBridge.RepairedReader.evaluator_read_record_memory_correct
  ```


## Original 8086 keyboard firmware progress

These are actual decoded handler steps and RAM facts used toward a concrete keyboard-availability instance for the original interpreter main theorem. They do not establish the whole handler, queue service, ABI, guarded availability or complete interpreter correctness.

- **saved_memory** — [`SectorLisp.X86.FirmwareKeyboardCommitKey.saved_memory`](SectorLisp/X86/KeyboardCommitKeyKernelCheck.lean). Actual loaded handler and CS/DS/IP assumptions are explicit; no intended key, completed firmware or interpreter result is assumed.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardCommitKeyKernelCheck SectorLisp.X86.FirmwareKeyboardCommitKey.saved_memory
  ```

- **saved_words** — [`SectorLisp.X86.FirmwareKeyboardCommitKey.saved_words`](SectorLisp/X86/KeyboardCommitKeyKernelCheck.lean). Actual loaded handler and CS/DS/IP assumptions are explicit; no intended key, completed firmware or interpreter result is assumed.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardCommitKeyKernelCheck SectorLisp.X86.FirmwareKeyboardCommitKey.saved_words
  ```

- **commit_key_actual** — [`SectorLisp.X86.FirmwareKeyboardCommitKey.commit_key_actual`](SectorLisp/X86/KeyboardCommitKeyKernelCheck.lean). Actual loaded handler and CS/DS/IP assumptions are explicit; no intended key, completed firmware or interpreter result is assumed.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardCommitKeyKernelCheck SectorLisp.X86.FirmwareKeyboardCommitKey.commit_key_actual
  ```


## Corrected READ source interface

The corrected READ interface refreshes atom fields from its complete final source records. The actual native31 proof and all five non-I/O primitive executions retain the record-coherent evaluator state. Source-only costs cover all four parameterized source families; full mutual WASM correctness and original firmware availability remain open.

- **refresh_fields_frame** — [`SectorLisp.AssemblyReader.refresh_fields_frame`](SectorLisp/AssemblyReadFields.lean). Explicit corrected READ source boundary; source-only definitions or costs do not establish machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.AssemblyReadFields SectorLisp.AssemblyReader.refresh_fields_frame
  ```

- **read_fields_of_read** — [`SectorLisp.AssemblyReader.read_fields_of_read`](SectorLisp/AssemblyReadFields.lean). Explicit corrected READ source boundary; source-only definitions or costs do not establish machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.AssemblyReadFields SectorLisp.AssemblyReader.read_fields_of_read
  ```

- **read_fields_atomic** — [`SectorLisp.AssemblyReader.read_fields_atomic`](SectorLisp/AssemblyReadFields.lean). Explicit corrected READ source boundary; source-only definitions or costs do not establish machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.AssemblyReadFields SectorLisp.AssemblyReader.read_fields_atomic
  ```

- **read_fields_source** — [`SectorLisp.AssemblyReader.read_fields_source`](SectorLisp/AssemblyReadFields.lean). Explicit corrected READ source boundary; source-only definitions or costs do not establish machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.AssemblyReadFields SectorLisp.AssemblyReader.read_fields_source
  ```



## Corrected READ evaluator integration

The corrected READ interface refreshes atom fields from its complete final source records. The actual native31 proof and all five non-I/O primitive executions retain the record-coherent evaluator state. Source-only costs cover all four parameterized source families; full mutual WASM correctness and original firmware availability remain open.

- **source_record_byte** — [`SectorLisp.WasmBridge.RepairedReader.source_record_byte`](wasm-interpreter-proof/SectorLispWasm/RepairedReadFieldSemantics.lean). Same actual WASM machine and finite runtime/memory/resource premises; complete mutual interpreter simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadFieldSemantics SectorLisp.WasmBridge.RepairedReader.source_record_byte
  ```

- **source_record_fields** — [`SectorLisp.WasmBridge.RepairedReader.source_record_fields`](wasm-interpreter-proof/SectorLispWasm/RepairedReadFieldSemantics.lean). Same actual WASM machine and finite runtime/memory/resource premises; complete mutual interpreter simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadFieldSemantics SectorLisp.WasmBridge.RepairedReader.source_record_fields
  ```

- **refreshed_eval_memory** — [`SectorLisp.WasmBridge.RepairedReader.ReaderMemory.refreshed_eval_memory`](wasm-interpreter-proof/SectorLispWasm/RepairedReadFieldSemantics.lean). Same actual WASM machine and finite runtime/memory/resource premises; complete mutual interpreter simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadFieldSemantics SectorLisp.WasmBridge.RepairedReader.ReaderMemory.refreshed_eval_memory
  ```

- **refreshed_domain_not_protected** — [`SectorLisp.WasmBridge.RepairedReader.ReaderMemory.refreshed_domain_not_protected`](wasm-interpreter-proof/SectorLispWasm/RepairedReadFieldSemantics.lean). Same actual WASM machine and finite runtime/memory/resource premises; complete mutual interpreter simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadFieldSemantics SectorLisp.WasmBridge.RepairedReader.ReaderMemory.refreshed_domain_not_protected
  ```

- **read_fields_evaluator_correct** — [`SectorLisp.WasmBridge.RepairedReader.read_fields_evaluator_correct`](wasm-interpreter-proof/SectorLispWasm/RepairedReadFieldSemantics.lean). Same actual WASM machine and finite runtime/memory/resource premises; complete mutual interpreter simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadFieldSemantics SectorLisp.WasmBridge.RepairedReader.read_fields_evaluator_correct
  ```

- **native_fields** — [`SectorLisp.WasmBridge.RepairedReader.RecordEvaluationState.native_fields`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationState.lean). Same actual WASM machine and finite runtime/memory/resource premises; complete mutual interpreter simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationState SectorLisp.WasmBridge.RepairedReader.RecordEvaluationState.native_fields
  ```

- **read_fields_record_state** — [`SectorLisp.WasmBridge.RepairedReader.read_fields_record_state`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationState.lean). Same actual WASM machine and finite runtime/memory/resource premises; complete mutual interpreter simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationState SectorLisp.WasmBridge.RepairedReader.read_fields_record_state
  ```

- **afterTick** — [`SectorLisp.WasmBridge.RepairedReader.RecordEvaluationState.afterTick`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrimitives.lean). Same actual WASM machine and finite runtime/memory/resource premises; complete mutual interpreter simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrimitives SectorLisp.WasmBridge.RepairedReader.RecordEvaluationState.afterTick
  ```

- **record_apply_atom_correct** — [`SectorLisp.WasmBridge.RepairedReader.record_apply_atom_correct`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrimitives.lean). Same actual WASM machine and finite runtime/memory/resource premises; complete mutual interpreter simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrimitives SectorLisp.WasmBridge.RepairedReader.record_apply_atom_correct
  ```

- **record_apply_eq_correct** — [`SectorLisp.WasmBridge.RepairedReader.record_apply_eq_correct`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrimitives.lean). Same actual WASM machine and finite runtime/memory/resource premises; complete mutual interpreter simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrimitives SectorLisp.WasmBridge.RepairedReader.record_apply_eq_correct
  ```

- **record_apply_car_correct** — [`SectorLisp.WasmBridge.RepairedReader.record_apply_car_correct`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrimitives.lean). Same actual WASM machine and finite runtime/memory/resource premises; complete mutual interpreter simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrimitives SectorLisp.WasmBridge.RepairedReader.record_apply_car_correct
  ```

- **record_apply_cdr_correct** — [`SectorLisp.WasmBridge.RepairedReader.record_apply_cdr_correct`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrimitives.lean). Same actual WASM machine and finite runtime/memory/resource premises; complete mutual interpreter simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrimitives SectorLisp.WasmBridge.RepairedReader.record_apply_cdr_correct
  ```

- **record_apply_cons_correct** — [`SectorLisp.WasmBridge.RepairedReader.record_apply_cons_correct`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrimitives.lean). Same actual WASM machine and finite runtime/memory/resource premises; complete mutual interpreter simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrimitives SectorLisp.WasmBridge.RepairedReader.record_apply_cons_correct
  ```

- **record_primitive_cost_spec** — [`SectorLisp.WasmBridge.record_primitive_cost_spec`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrimitiveCost.lean). Explicit corrected READ source boundary; source-only definitions or costs do not establish machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrimitiveCost SectorLisp.WasmBridge.record_primitive_cost_spec
  ```

- **record_eval_cost_exists** — [`SectorLisp.WasmBridge.record_eval_cost_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrimitiveCost.lean). Explicit corrected READ source boundary; source-only definitions or costs do not establish machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrimitiveCost SectorLisp.WasmBridge.record_eval_cost_exists
  ```

- **record_evlis_cost_exists** — [`SectorLisp.WasmBridge.record_evlis_cost_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrimitiveCost.lean). Explicit corrected READ source boundary; source-only definitions or costs do not establish machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrimitiveCost SectorLisp.WasmBridge.record_evlis_cost_exists
  ```

- **record_evcon_cost_exists** — [`SectorLisp.WasmBridge.record_evcon_cost_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrimitiveCost.lean). Explicit corrected READ source boundary; source-only definitions or costs do not establish machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrimitiveCost SectorLisp.WasmBridge.record_evcon_cost_exists
  ```

- **record_apply_cost_exists** — [`SectorLisp.WasmBridge.record_apply_cost_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrimitiveCost.lean). Explicit corrected READ source boundary; source-only definitions or costs do not establish machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrimitiveCost SectorLisp.WasmBridge.record_apply_cost_exists
  ```

- **record_primitive_source_effects** — [`SectorLisp.WasmBridge.record_primitive_source_effects`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrimitiveCost.lean). Explicit corrected READ source boundary; source-only definitions or costs do not establish machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrimitiveCost SectorLisp.WasmBridge.record_primitive_source_effects
  ```

- **read_fields_cost_erases** — [`SectorLisp.WasmBridge.read_fields_cost_erases`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrimitiveCost.lean). Explicit corrected READ source boundary; source-only definitions or costs do not establish machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrimitiveCost SectorLisp.WasmBridge.read_fields_cost_erases
  ```

- **read_fields_cost_exists** — [`SectorLisp.WasmBridge.read_fields_cost_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrimitiveCost.lean). Explicit corrected READ source boundary; source-only definitions or costs do not establish machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrimitiveCost SectorLisp.WasmBridge.read_fields_cost_exists
  ```


## Corrected READ recursive source and machine steps

These are established partial results for the corrected source interface and the existing executable interpreters. All 18 source constructors retain their result, event, GC and name-boundary structure. This does not complete all mutual machine branches or original keyboard availability.

- **record_named_read_cost_erases** — [`SectorLisp.WasmBridge.record_named_read_cost_erases`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceCost.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceCost SectorLisp.WasmBridge.record_named_read_cost_erases
  ```

- **record_named_print_cost_erases** — [`SectorLisp.WasmBridge.record_named_print_cost_erases`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceCost.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceCost SectorLisp.WasmBridge.record_named_print_cost_erases
  ```

- **record_named_read_cost_extension** — [`SectorLisp.WasmBridge.record_named_read_cost_extension`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceCost.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceCost SectorLisp.WasmBridge.record_named_read_cost_extension
  ```

- **record_named_print_cost_extension** — [`SectorLisp.WasmBridge.record_named_print_cost_extension`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceCost.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceCost SectorLisp.WasmBridge.record_named_print_cost_extension
  ```

- **record_named_eval_cost_erases** — [`SectorLisp.WasmBridge.record_named_eval_cost_erases`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_eval_cost_erases
  ```

- **record_named_eval_cost_extension** — [`SectorLisp.WasmBridge.record_named_eval_cost_extension`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_eval_cost_extension
  ```

- **record_named_eval_original** — [`SectorLisp.WasmBridge.record_named_eval_original`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_eval_original
  ```

- **record_named_eval_preserves_spelling** — [`SectorLisp.WasmBridge.record_named_eval_preserves_spelling`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_eval_preserves_spelling
  ```

- **record_named_eval_source_trace** — [`SectorLisp.WasmBridge.record_named_eval_source_trace`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_eval_source_trace
  ```

- **record_named_evlis_cost_erases** — [`SectorLisp.WasmBridge.record_named_evlis_cost_erases`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_evlis_cost_erases
  ```

- **record_named_evlis_cost_extension** — [`SectorLisp.WasmBridge.record_named_evlis_cost_extension`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_evlis_cost_extension
  ```

- **record_named_evlis_original** — [`SectorLisp.WasmBridge.record_named_evlis_original`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_evlis_original
  ```

- **record_named_evlis_preserves_spelling** — [`SectorLisp.WasmBridge.record_named_evlis_preserves_spelling`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_evlis_preserves_spelling
  ```

- **record_named_evlis_source_trace** — [`SectorLisp.WasmBridge.record_named_evlis_source_trace`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_evlis_source_trace
  ```

- **record_named_evcon_cost_erases** — [`SectorLisp.WasmBridge.record_named_evcon_cost_erases`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_evcon_cost_erases
  ```

- **record_named_evcon_cost_extension** — [`SectorLisp.WasmBridge.record_named_evcon_cost_extension`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_evcon_cost_extension
  ```

- **record_named_evcon_original** — [`SectorLisp.WasmBridge.record_named_evcon_original`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_evcon_original
  ```

- **record_named_evcon_preserves_spelling** — [`SectorLisp.WasmBridge.record_named_evcon_preserves_spelling`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_evcon_preserves_spelling
  ```

- **record_named_evcon_source_trace** — [`SectorLisp.WasmBridge.record_named_evcon_source_trace`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_evcon_source_trace
  ```

- **record_named_apply_cost_erases** — [`SectorLisp.WasmBridge.record_named_apply_cost_erases`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_apply_cost_erases
  ```

- **record_named_apply_cost_extension** — [`SectorLisp.WasmBridge.record_named_apply_cost_extension`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_apply_cost_extension
  ```

- **record_named_apply_original** — [`SectorLisp.WasmBridge.record_named_apply_original`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_apply_original
  ```

- **record_named_apply_preserves_spelling** — [`SectorLisp.WasmBridge.record_named_apply_preserves_spelling`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_apply_preserves_spelling
  ```

- **record_named_apply_source_trace** — [`SectorLisp.WasmBridge.record_named_apply_source_trace`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedSourceProperties.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedSourceProperties SectorLisp.WasmBridge.record_named_apply_source_trace
  ```

- **record_nil_correct** — [`SectorLisp.WasmBridge.RepairedReader.record_nil_correct`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationBase.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationBase SectorLisp.WasmBridge.RepairedReader.record_nil_correct
  ```

- **record_symbol_correct** — [`SectorLisp.WasmBridge.RepairedReader.record_symbol_correct`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationBase.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationBase SectorLisp.WasmBridge.RepairedReader.record_symbol_correct
  ```

- **record_quote_correct** — [`SectorLisp.WasmBridge.RepairedReader.record_quote_correct`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationBase.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationBase SectorLisp.WasmBridge.RepairedReader.record_quote_correct
  ```

- **printMemory** — [`SectorLisp.WasmBridge.RepairedReader.RecordEvaluationState.printMemory`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrint.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrint SectorLisp.WasmBridge.RepairedReader.RecordEvaluationState.printMemory
  ```

- **record_apply_print_correct** — [`SectorLisp.WasmBridge.RepairedReader.record_apply_print_correct`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrint.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrint SectorLisp.WasmBridge.RepairedReader.record_apply_print_correct
  ```

- **record_read_value_correct** — [`SectorLisp.WasmBridge.RepairedReader.record_read_value_correct`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordReadValue.lean). Corrected READ semantics; source properties do not establish machine correctness. Machine lemmas retain explicit finite runtime, memory and host/resource duties; the complete mutual simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordReadValue SectorLisp.WasmBridge.RepairedReader.record_read_value_correct
  ```


- **record_apply_read_correct** — [`SectorLisp.WasmBridge.RepairedReader.record_apply_read_correct`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordApplyRead.lean). Full actual Apply19 READ with one native31 pending reset and complete coherent post-state; explicit finite host/resource duties remain. Full mutual interpreter simulation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordApplyRead SectorLisp.WasmBridge.RepairedReader.record_apply_read_correct
  ```

## Original keyboard SI restoration

These are established partial results for the corrected source interface and the existing executable interpreters. All 18 source constructors retain their result, event, GC and name-boundary structure. This does not complete all mutual machine branches or original keyboard availability.

- **restored_ram** — [`SectorLisp.X86.FirmwareKeyboardRestoreSi.restored_ram`](SectorLisp/X86/KeyboardRestoreSiKernelCheck.lean). Concrete handler steps and actual RAM facts; full keyboard service, ABI and availability remain open.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardRestoreSiKernelCheck SectorLisp.X86.FirmwareKeyboardRestoreSi.restored_ram
  ```

- **restore_si_actual** — [`SectorLisp.X86.FirmwareKeyboardRestoreSi.restore_si_actual`](SectorLisp/X86/KeyboardRestoreSiKernelCheck.lean). Concrete handler steps and actual RAM facts; full keyboard service, ABI and availability remain open.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardRestoreSiKernelCheck SectorLisp.X86.FirmwareKeyboardRestoreSi.restore_si_actual
  ```


## Corrected initialized state and source heap GC

These entries derive actual initialized record coherence or complete corrected source heap properties and concrete original firmware suffix steps. Source GC certificates retain their explicit mark/capacity bounds. This does not finish the complete mutual machine proof or original firmware availability.

- **record_initial_state** — [`SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator.record_initial_state`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordInitialized.lean). Initialized atom-valued record representation or source heap/GC properties; finite source/resource premises remain explicit. Complete mutual WASM correctness and raw-field/failure scope remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordInitialized SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator.record_initial_state
  ```

- **record_atomic_atoms** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_atomic_atoms`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordHeapInvariant.lean). Initialized atom-valued record representation or source heap/GC properties; finite source/resource premises remain explicit. Complete mutual WASM correctness and raw-field/failure scope remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_atomic_atoms
  ```

- **primitive_record_read_heap** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.primitive_record_read_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordHeapInvariant.lean). Initialized atom-valued record representation or source heap/GC properties; finite source/resource premises remain explicit. Complete mutual WASM correctness and raw-field/failure scope remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.primitive_record_read_heap
  ```

- **eval_heap** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap.eval_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvalHeapInvariant.lean). Initialized atom-valued record representation or source heap/GC properties; finite source/resource premises remain explicit. Complete mutual WASM correctness and raw-field/failure scope remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvalHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap.eval_heap
  ```

- **evlis_heap** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap.evlis_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvalHeapInvariant.lean). Initialized atom-valued record representation or source heap/GC properties; finite source/resource premises remain explicit. Complete mutual WASM correctness and raw-field/failure scope remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvalHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap.evlis_heap
  ```

- **evcon_heap** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap.evcon_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvalHeapInvariant.lean). Initialized atom-valued record representation or source heap/GC properties; finite source/resource premises remain explicit. Complete mutual WASM correctness and raw-field/failure scope remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvalHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap.evcon_heap
  ```

- **apply_heap** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap.apply_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvalHeapInvariant.lean). Initialized atom-valued record representation or source heap/GC properties; finite source/resource premises remain explicit. Complete mutual WASM correctness and raw-field/failure scope remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvalHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap.apply_heap
  ```

- **parsed_evaluator_invariants** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap.parsed_evaluator_invariants`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordParsedEvalHeap.lean). Initialized atom-valued record representation or source heap/GC properties; finite source/resource premises remain explicit. Complete mutual WASM correctness and raw-field/failure scope remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordParsedEvalHeap SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap.parsed_evaluator_invariants
  ```

- **parsed_eval_heap** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap.parsed_eval_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordParsedEvalHeap.lean). Initialized atom-valued record representation or source heap/GC properties; finite source/resource premises remain explicit. Complete mutual WASM correctness and raw-field/failure scope remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordParsedEvalHeap SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap.parsed_eval_heap
  ```

- **parsed_eval_gc_exists** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap.parsed_eval_gc_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordParsedEvalHeap.lean). Initialized atom-valued record representation or source heap/GC properties; finite source/resource premises remain explicit. Complete mutual WASM correctness and raw-field/failure scope remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordParsedEvalHeap SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordHeap.parsed_eval_gc_exists
  ```



## Original keyboard return and exit

These entries derive actual initialized record coherence or complete corrected source heap properties and concrete original firmware suffix steps. Source GC certificates retain their explicit mark/capacity bounds. This does not finish the complete mutual machine proof or original firmware availability.

- **return_memory** — [`SectorLisp.X86.FirmwareKeyboardReturnWord.return_memory`](SectorLisp/X86/KeyboardReturnWordKernelCheck.lean). Actual decoded handler steps and RAM/stack facts; complete keyboard service, ABI and availability remain open.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardReturnWordKernelCheck SectorLisp.X86.FirmwareKeyboardReturnWord.return_memory
  ```

- **return_words** — [`SectorLisp.X86.FirmwareKeyboardReturnWord.return_words`](SectorLisp/X86/KeyboardReturnWordKernelCheck.lean). Actual decoded handler steps and RAM/stack facts; complete keyboard service, ABI and availability remain open.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardReturnWordKernelCheck SectorLisp.X86.FirmwareKeyboardReturnWord.return_words
  ```

- **push_restore_actual** — [`SectorLisp.X86.FirmwareKeyboardReturnWord.push_restore_actual`](SectorLisp/X86/KeyboardReturnWordKernelCheck.lean). Actual decoded handler steps and RAM/stack facts; complete keyboard service, ABI and availability remain open.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardReturnWordKernelCheck SectorLisp.X86.FirmwareKeyboardReturnWord.push_restore_actual
  ```

- **exit_frame** — [`SectorLisp.X86.FirmwareKeyboardExit.exit_frame`](SectorLisp/X86/KeyboardExitKernelCheck.lean). Actual decoded handler steps and RAM/stack facts; complete keyboard service, ABI and availability remain open.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardExitKernelCheck SectorLisp.X86.FirmwareKeyboardExit.exit_frame
  ```

- **exit_actual** — [`SectorLisp.X86.FirmwareKeyboardExit.exit_actual`](SectorLisp/X86/KeyboardExitKernelCheck.lean). Actual decoded handler steps and RAM/stack facts; complete keyboard service, ABI and availability remain open.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardExitKernelCheck SectorLisp.X86.FirmwareKeyboardExit.exit_actual
  ```


## Original keyboard input pipeline

The complete interpreter proof and concrete original firmware availability remain open.

- **private_ds_after_key_actual** — [`SectorLisp.X86.FirmwareKeyboardPrivateDsAfterKey.private_ds_after_key_actual`](SectorLisp/X86/KeyboardPrivateDsAfterKeyKernelCheck.lean). Actual IP18-20 instructions restore DS from the real stack; service, ABI and availability remain open.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardPrivateDsAfterKeyKernelCheck SectorLisp.X86.FirmwareKeyboardPrivateDsAfterKey.private_ds_after_key_actual
  ```

- **input_segment_actual** — [`SectorLisp.X86.FirmwareKeyboardInputSegment.input_segment_actual`](SectorLisp/X86/KeyboardInputSegmentKernelCheck.lean). Actual IP12-17 instructions load DS from real stack RAM; full queue/RAM compatibility remains open.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardInputSegmentKernelCheck SectorLisp.X86.FirmwareKeyboardInputSegment.input_segment_actual
  ```

- **input_read_commit_actual** — [`SectorLisp.X86.FirmwareKeyboardInputReadPipeline.input_read_commit_actual`](SectorLisp/X86/KeyboardInputReadPipelineKernelCheck.lean). Complete actual IP12-28 pipeline commits the word read from real post-segment-load RAM and advances its cursor. Full firmware service, ABI and queue/RAM compatibility remain open.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardInputReadPipelineKernelCheck SectorLisp.X86.FirmwareKeyboardInputReadPipeline.input_read_commit_actual
  ```


## Corrected recursive contract and base calls

The complete interpreter proof and concrete original firmware availability remain open.

- **RecordEvaluationInputs** — [`SectorLisp.WasmBridge.RepairedReader.RecordEvaluationInputs`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationSimulation.lean). Specification definition for the full record-coherent recursive contract; this is not a correctness proof.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationSimulation SectorLisp.WasmBridge.RepairedReader.RecordEvaluationInputs
  ```

- **RecordEvaluationResult** — [`SectorLisp.WasmBridge.RepairedReader.RecordEvaluationResult`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationSimulation.lean). Specification definition for the full record-coherent recursive contract; this is not a correctness proof.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationSimulation SectorLisp.WasmBridge.RepairedReader.RecordEvaluationResult
  ```

- **RecordEvaluationSimulation** — [`SectorLisp.WasmBridge.RepairedReader.RecordEvaluationSimulation`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationSimulation.lean). Specification definition for the full record-coherent recursive contract; this is not a correctness proof.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationSimulation SectorLisp.WasmBridge.RepairedReader.RecordEvaluationSimulation
  ```

- **record_uniform_nil** — [`SectorLisp.WasmBridge.RepairedReader.record_uniform_nil`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordUniformBase.lean). Actual NIL, symbol or QUOTE call returns the full common recursive contract with record coherence and ordered I/O. Complete mutual recursion and per-node certificate existence remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordUniformBase SectorLisp.WasmBridge.RepairedReader.record_uniform_nil
  ```

- **record_uniform_eval_nil** — [`SectorLisp.WasmBridge.RepairedReader.record_uniform_eval_nil`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordUniformBase.lean). Actual NIL, symbol or QUOTE call returns the full common recursive contract with record coherence and ordered I/O. Complete mutual recursion and per-node certificate existence remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordUniformBase SectorLisp.WasmBridge.RepairedReader.record_uniform_eval_nil
  ```

- **record_uniform_evlis_nil** — [`SectorLisp.WasmBridge.RepairedReader.record_uniform_evlis_nil`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordUniformBase.lean). Actual NIL, symbol or QUOTE call returns the full common recursive contract with record coherence and ordered I/O. Complete mutual recursion and per-node certificate existence remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordUniformBase SectorLisp.WasmBridge.RepairedReader.record_uniform_evlis_nil
  ```

- **record_uniform_symbol** — [`SectorLisp.WasmBridge.RepairedReader.record_uniform_symbol`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordUniformBase.lean). Actual NIL, symbol or QUOTE call returns the full common recursive contract with record coherence and ordered I/O. Complete mutual recursion and per-node certificate existence remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordUniformBase SectorLisp.WasmBridge.RepairedReader.record_uniform_symbol
  ```

- **record_uniform_quote** — [`SectorLisp.WasmBridge.RepairedReader.record_uniform_quote`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordUniformBase.lean). Actual NIL, symbol or QUOTE call returns the full common recursive contract with record coherence and ordered I/O. Complete mutual recursion and per-node certificate existence remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordUniformBase SectorLisp.WasmBridge.RepairedReader.record_uniform_quote
  ```


## Corrected recursive machine branches

These entries construct current COND, Evlis and Evcon calls and transport the common recursive state/resources. Child hypotheses remain duties for the complete mutual induction. Ordinary application, anonymous functions, resolution, certificate existence and full interpreter correctness remain open.

- **RecordEvaluationInputs.afterSilent** — [`SectorLisp.WasmBridge.RepairedReader.RecordEvaluationInputs.afterSilent`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationResources.lean). Actual recursive call composition or resource transport using current record-derived fields. Child hypotheses use the same full state/I-O contract; source allocation/capacity bounds remain explicit. This is not complete mutual correctness or certificate existence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationResources SectorLisp.WasmBridge.RepairedReader.RecordEvaluationInputs.afterSilent
  ```

- **RecordEvaluationInputs.tracePrefix** — [`SectorLisp.WasmBridge.RepairedReader.RecordEvaluationInputs.tracePrefix`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationPrefix.lean). Actual recursive call composition or resource transport using current record-derived fields. Child hypotheses use the same full state/I-O contract; source allocation/capacity bounds remain explicit. This is not complete mutual correctness or certificate existence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationPrefix SectorLisp.WasmBridge.RepairedReader.RecordEvaluationInputs.tracePrefix
  ```

- **RecordEvaluationInputs.afterPrefix** — [`SectorLisp.WasmBridge.RepairedReader.RecordEvaluationInputs.afterPrefix`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationPrefix.lean). Actual recursive call composition or resource transport using current record-derived fields. Child hypotheses use the same full state/I-O contract; source allocation/capacity bounds remain explicit. This is not complete mutual correctness or certificate existence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationPrefix SectorLisp.WasmBridge.RepairedReader.RecordEvaluationInputs.afterPrefix
  ```

- **record_evaluation_conditional** — [`SectorLisp.WasmBridge.RepairedReader.record_evaluation_conditional`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationConditional.lean). Actual recursive call composition or resource transport using current record-derived fields. Child hypotheses use the same full state/I-O contract; source allocation/capacity bounds remain explicit. This is not complete mutual correctness or certificate existence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationConditional SectorLisp.WasmBridge.RepairedReader.record_evaluation_conditional
  ```

- **record_evaluation_evlis_cons** — [`SectorLisp.WasmBridge.RepairedReader.record_evaluation_evlis_cons`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationEvlis.lean). Actual recursive call composition or resource transport using current record-derived fields. Child hypotheses use the same full state/I-O contract; source allocation/capacity bounds remain explicit. This is not complete mutual correctness or certificate existence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationEvlis SectorLisp.WasmBridge.RepairedReader.record_evaluation_evlis_cons
  ```

- **RecordEvaluationInputs.afterHit** — [`SectorLisp.WasmBridge.RepairedReader.RecordEvaluationInputs.afterHit`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationHit.lean). Actual recursive call composition or resource transport using current record-derived fields. Child hypotheses use the same full state/I-O contract; source allocation/capacity bounds remain explicit. This is not complete mutual correctness or certificate existence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationHit SectorLisp.WasmBridge.RepairedReader.RecordEvaluationInputs.afterHit
  ```

- **record_evaluation_evcon_predicate** — [`SectorLisp.WasmBridge.RepairedReader.record_evaluation_evcon_predicate`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationEvcon.lean). Actual recursive call composition or resource transport using current record-derived fields. Child hypotheses use the same full state/I-O contract; source allocation/capacity bounds remain explicit. This is not complete mutual correctness or certificate existence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationEvcon SectorLisp.WasmBridge.RepairedReader.record_evaluation_evcon_predicate
  ```

- **record_evaluation_evcon_selected** — [`SectorLisp.WasmBridge.RepairedReader.record_evaluation_evcon_selected`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationEvconCases.lean). Actual recursive call composition or resource transport using current record-derived fields. Child hypotheses use the same full state/I-O contract; source allocation/capacity bounds remain explicit. This is not complete mutual correctness or certificate existence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationEvconCases SectorLisp.WasmBridge.RepairedReader.record_evaluation_evcon_selected
  ```

- **record_evaluation_evcon_skipped** — [`SectorLisp.WasmBridge.RepairedReader.record_evaluation_evcon_skipped`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationEvconCases.lean). Actual recursive call composition or resource transport using current record-derived fields. Child hypotheses use the same full state/I-O contract; source allocation/capacity bounds remain explicit. This is not complete mutual correctness or certificate existence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationEvconCases SectorLisp.WasmBridge.RepairedReader.record_evaluation_evcon_skipped
  ```

## Corrected all18 mutual simulation and initialized program

All four mutual simulations construct actual runs for all 18 explicitly certified source constructors. The initialized READ→parse boundary→Eval theorem constructs both exported calls and derives the READ cost. These results require source certificates and finite resource conditions; certificate existence and full interpreter correctness remain open.

- **record_uniform_apply_atom** — [`SectorLisp.WasmBridge.RepairedReader.record_uniform_apply_atom`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordUniformPrimitives.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordUniformPrimitives SectorLisp.WasmBridge.RepairedReader.record_uniform_apply_atom
  ```

- **record_uniform_apply_eq** — [`SectorLisp.WasmBridge.RepairedReader.record_uniform_apply_eq`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordUniformPrimitives.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordUniformPrimitives SectorLisp.WasmBridge.RepairedReader.record_uniform_apply_eq
  ```

- **record_uniform_apply_car** — [`SectorLisp.WasmBridge.RepairedReader.record_uniform_apply_car`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordUniformPrimitives.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordUniformPrimitives SectorLisp.WasmBridge.RepairedReader.record_uniform_apply_car
  ```

- **record_uniform_apply_cdr** — [`SectorLisp.WasmBridge.RepairedReader.record_uniform_apply_cdr`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordUniformPrimitives.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordUniformPrimitives SectorLisp.WasmBridge.RepairedReader.record_uniform_apply_cdr
  ```

- **record_uniform_apply_cons** — [`SectorLisp.WasmBridge.RepairedReader.record_uniform_apply_cons`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordUniformPrimitives.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordUniformPrimitives SectorLisp.WasmBridge.RepairedReader.record_uniform_apply_cons
  ```

- **record_named_source_read_simulation** — [`SectorLisp.WasmBridge.RepairedReader.record_named_source_read_simulation`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedPrimitiveSource.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedPrimitiveSource SectorLisp.WasmBridge.RepairedReader.record_named_source_read_simulation
  ```

- **record_named_source_print_simulation** — [`SectorLisp.WasmBridge.RepairedReader.record_named_source_print_simulation`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNamedPrimitiveSource.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNamedPrimitiveSource SectorLisp.WasmBridge.RepairedReader.record_named_source_print_simulation
  ```

- **record_uniform_primitive** — [`SectorLisp.WasmBridge.RepairedReader.record_uniform_primitive`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordUniformBuiltins.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordUniformBuiltins SectorLisp.WasmBridge.RepairedReader.record_uniform_primitive
  ```

- **record_evaluation_anonymous_simulation** — [`SectorLisp.WasmBridge.RepairedReader.record_evaluation_anonymous_simulation`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationAnonymous.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationAnonymous SectorLisp.WasmBridge.RepairedReader.record_evaluation_anonymous_simulation
  ```

- **record_evaluation_resolve_simulation** — [`SectorLisp.WasmBridge.RepairedReader.record_evaluation_resolve_simulation`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationResolve.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationResolve SectorLisp.WasmBridge.RepairedReader.record_evaluation_resolve_simulation
  ```

- **record_evaluation_ordinary_wrapper** — [`SectorLisp.WasmBridge.RepairedReader.record_evaluation_ordinary_wrapper`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationOrdinary.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationOrdinary SectorLisp.WasmBridge.RepairedReader.record_evaluation_ordinary_wrapper
  ```

- **collectorInitial** — [`SectorLisp.WasmBridge.RepairedReader.RecordEvaluationInputs.collectorInitial`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCollectorInitial.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCollectorInitial SectorLisp.WasmBridge.RepairedReader.RecordEvaluationInputs.collectorInitial
  ```

- **afterCollectorCopy** — [`SectorLisp.WasmBridge.RepairedReader.RecordEvaluationState.afterCollectorCopy`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCollectorInitial.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCollectorInitial SectorLisp.WasmBridge.RepairedReader.RecordEvaluationState.afterCollectorCopy
  ```

- **record_collect_source_peak_simulation** — [`SectorLisp.WasmBridge.RepairedReader.record_collect_source_peak_simulation`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCollectorPeakSimulation.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCollectorPeakSimulation SectorLisp.WasmBridge.RepairedReader.record_collect_source_peak_simulation
  ```

- **record_evaluation_application_prefix** — [`SectorLisp.WasmBridge.RepairedReader.record_evaluation_application_prefix`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationApplicationPrefix.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationApplicationPrefix SectorLisp.WasmBridge.RepairedReader.record_evaluation_application_prefix
  ```

- **record_evaluation_application_collected** — [`SectorLisp.WasmBridge.RepairedReader.record_evaluation_application_collected`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationApplicationCollected.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationApplicationCollected SectorLisp.WasmBridge.RepairedReader.record_evaluation_application_collected
  ```

- **record_evaluation_ordinary_collected** — [`SectorLisp.WasmBridge.RepairedReader.record_evaluation_ordinary_collected`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvaluationApplicationCollected.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvaluationApplicationCollected SectorLisp.WasmBridge.RepairedReader.record_evaluation_ordinary_collected
  ```

- **RecordCertifiedEvalCost** — [`SectorLisp.WasmBridge.RecordCertifiedEvalCost`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedSourceCost.lean). Explicit source certificate or execution contract definition; this is not a theorem or a certificate existence proof.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedSourceCost SectorLisp.WasmBridge.RecordCertifiedEvalCost
  ```

- **RecordCertifiedEvlisCost** — [`SectorLisp.WasmBridge.RecordCertifiedEvlisCost`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedSourceCost.lean). Explicit source certificate or execution contract definition; this is not a theorem or a certificate existence proof.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedSourceCost SectorLisp.WasmBridge.RecordCertifiedEvlisCost
  ```

- **RecordCertifiedEvconCost** — [`SectorLisp.WasmBridge.RecordCertifiedEvconCost`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedSourceCost.lean). Explicit source certificate or execution contract definition; this is not a theorem or a certificate existence proof.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedSourceCost SectorLisp.WasmBridge.RecordCertifiedEvconCost
  ```

- **RecordCertifiedApplyCost** — [`SectorLisp.WasmBridge.RecordCertifiedApplyCost`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedSourceCost.lean). Explicit source certificate or execution contract definition; this is not a theorem or a certificate existence proof.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedSourceCost SectorLisp.WasmBridge.RecordCertifiedApplyCost
  ```

- **record_certified_eval_cost_erases** — [`SectorLisp.WasmBridge.record_certified_eval_cost_erases`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedSourceProperties.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedSourceProperties SectorLisp.WasmBridge.record_certified_eval_cost_erases
  ```

- **record_certified_eval_resources** — [`SectorLisp.WasmBridge.record_certified_eval_resources`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedSourceProperties.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedSourceProperties SectorLisp.WasmBridge.record_certified_eval_resources
  ```

- **record_certified_eval_original** — [`SectorLisp.WasmBridge.record_certified_eval_original`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedSourceProperties.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedSourceProperties SectorLisp.WasmBridge.record_certified_eval_original
  ```

- **record_certified_evlis_cost_erases** — [`SectorLisp.WasmBridge.record_certified_evlis_cost_erases`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedSourceProperties.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedSourceProperties SectorLisp.WasmBridge.record_certified_evlis_cost_erases
  ```

- **record_certified_evlis_resources** — [`SectorLisp.WasmBridge.record_certified_evlis_resources`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedSourceProperties.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedSourceProperties SectorLisp.WasmBridge.record_certified_evlis_resources
  ```

- **record_certified_evlis_original** — [`SectorLisp.WasmBridge.record_certified_evlis_original`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedSourceProperties.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedSourceProperties SectorLisp.WasmBridge.record_certified_evlis_original
  ```

- **record_certified_evcon_cost_erases** — [`SectorLisp.WasmBridge.record_certified_evcon_cost_erases`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedSourceProperties.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedSourceProperties SectorLisp.WasmBridge.record_certified_evcon_cost_erases
  ```

- **record_certified_evcon_resources** — [`SectorLisp.WasmBridge.record_certified_evcon_resources`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedSourceProperties.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedSourceProperties SectorLisp.WasmBridge.record_certified_evcon_resources
  ```

- **record_certified_evcon_original** — [`SectorLisp.WasmBridge.record_certified_evcon_original`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedSourceProperties.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedSourceProperties SectorLisp.WasmBridge.record_certified_evcon_original
  ```

- **record_certified_apply_cost_erases** — [`SectorLisp.WasmBridge.record_certified_apply_cost_erases`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedSourceProperties.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedSourceProperties SectorLisp.WasmBridge.record_certified_apply_cost_erases
  ```

- **record_certified_apply_resources** — [`SectorLisp.WasmBridge.record_certified_apply_resources`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedSourceProperties.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedSourceProperties SectorLisp.WasmBridge.record_certified_apply_resources
  ```

- **record_certified_apply_original** — [`SectorLisp.WasmBridge.record_certified_apply_original`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedSourceProperties.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedSourceProperties SectorLisp.WasmBridge.record_certified_apply_original
  ```

- **record_certified_eval_simulation** — [`SectorLisp.WasmBridge.RepairedReader.record_certified_eval_simulation`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedMutualSimulation.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedMutualSimulation SectorLisp.WasmBridge.RepairedReader.record_certified_eval_simulation
  ```

- **record_certified_evlis_simulation** — [`SectorLisp.WasmBridge.RepairedReader.record_certified_evlis_simulation`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedMutualSimulation.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedMutualSimulation SectorLisp.WasmBridge.RepairedReader.record_certified_evlis_simulation
  ```

- **record_certified_evcon_simulation** — [`SectorLisp.WasmBridge.RepairedReader.record_certified_evcon_simulation`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedMutualSimulation.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedMutualSimulation SectorLisp.WasmBridge.RepairedReader.record_certified_evcon_simulation
  ```

- **record_certified_apply_simulation** — [`SectorLisp.WasmBridge.RepairedReader.record_certified_apply_simulation`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedMutualSimulation.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCertifiedMutualSimulation SectorLisp.WasmBridge.RepairedReader.record_certified_apply_simulation
  ```

- **record_inputs** — [`SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator.record_inputs`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordInitializedCorrectness.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordInitializedCorrectness SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator.record_inputs
  ```

- **record_certified_eval** — [`SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator.record_certified_eval`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordInitializedCorrectness.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordInitializedCorrectness SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator.record_certified_eval
  ```

- **record_state** — [`SectorLisp.WasmBridge.RepairedReader.ParseBoundary.record_state`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordParseBoundary.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordParseBoundary SectorLisp.WasmBridge.RepairedReader.ParseBoundary.record_state
  ```

- **initialized_read_record** — [`SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.initialized_read_record`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordParsedRead.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordParsedRead SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.initialized_read_record
  ```

- **evaluation_inputs** — [`SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.evaluation_inputs`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordParsedRead.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordParsedRead SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.evaluation_inputs
  ```

- **requests_bound** — [`SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.requests_bound`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordParsedRead.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordParsedRead SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.requests_bound
  ```

- **events_bound** — [`SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.events_bound`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordParsedRead.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordParsedRead SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.events_bound
  ```

- **certified_program** — [`SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.certified_program`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordParsedProgram.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordParsedProgram SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.certified_program
  ```

- **observations** — [`SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.Execution.observations`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordParsedProgram.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordParsedProgram SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.Execution.observations
  ```

- **read_fields_program** — [`SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.read_fields_program`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordParsedProgram.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordParsedProgram SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.read_fields_program
  ```

- **Execution** — [`SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.Execution`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordParsedProgram.lean). Explicit source certificate or execution contract definition; this is not a theorem or a certificate existence proof.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordParsedProgram SectorLisp.WasmBridge.RepairedReader.RecordParsedProgram.Execution
  ```

- **runtime_word16_result** — [`SectorLisp.WasmBridge.RepairedReader.runtime_word16_result`](wasm-interpreter-proof/SectorLispWasm/RepairedPrintResultWidth.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintResultWidth SectorLisp.WasmBridge.RepairedReader.runtime_word16_result
  ```

- **print_result_word_bounded** — [`SectorLisp.WasmBridge.RepairedReader.print_result_word_bounded`](wasm-interpreter-proof/SectorLispWasm/RepairedPrintResultWidth.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintResultWidth SectorLisp.WasmBridge.RepairedReader.print_result_word_bounded
  ```

- **print_result_encoded_bounded** — [`SectorLisp.WasmBridge.RepairedReader.print_result_encoded_bounded`](wasm-interpreter-proof/SectorLispWasm/RepairedPrintResultWidth.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintResultWidth SectorLisp.WasmBridge.RepairedReader.print_result_encoded_bounded
  ```

- **print_result_decode_bounded** — [`SectorLisp.WasmBridge.RepairedReader.print_result_decode_bounded`](wasm-interpreter-proof/SectorLispWasm/RepairedPrintResultWidth.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintResultWidth SectorLisp.WasmBridge.RepairedReader.print_result_decode_bounded
  ```

- **apply_print_body_result_bounded** — [`SectorLisp.WasmBridge.RepairedReader.apply_print_body_result_bounded`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrintResult.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrintResult SectorLisp.WasmBridge.RepairedReader.apply_print_body_result_bounded
  ```

- **apply_print_result_bounded** — [`SectorLisp.WasmBridge.RepairedReader.apply_print_result_bounded`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrintResult.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrintResult SectorLisp.WasmBridge.RepairedReader.apply_print_result_bounded
  ```

- **record_apply_print_result_bounded** — [`SectorLisp.WasmBridge.RepairedReader.record_apply_print_result_bounded`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrintResult.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrintResult SectorLisp.WasmBridge.RepairedReader.record_apply_print_result_bounded
  ```

- **record_named_source_print_result_bounded** — [`SectorLisp.WasmBridge.RepairedReader.record_named_source_print_result_bounded`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrintResult.lean). Actual corrected record-derived execution, source-only property, or composition theorem. The four mutual simulations discharge every child induction hypothesis across all 18 certified constructors. Source certificate existence, mixed-GC/raw-field/failure scope, precise PRINT result-width bounds and full interpreter correctness remain open; no complete original firmware/ABI availability is asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrintResult SectorLisp.WasmBridge.RepairedReader.record_named_source_print_result_bounded
  ```

## Canonical PRINT and original first IRET body

- **print_word_canonical** — [`SectorLisp.WasmBridge.RepairedReader.print_word_canonical`](wasm-interpreter-proof/SectorLispWasm/RepairedPrintCanonicalResult.lean). Every accepted raw AX word has a canonical typed result and AX encoding is injective on canonical results. Heap liveness, raw/failure behavior and full interpreter correctness are separate duties.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintCanonicalResult SectorLisp.WasmBridge.RepairedReader.print_word_canonical
  ```

- **print_result_unique** — [`SectorLisp.WasmBridge.RepairedReader.print_result_unique`](wasm-interpreter-proof/SectorLispWasm/RepairedPrintCanonicalResult.lean). Every accepted raw AX word has a canonical typed result and AX encoding is injective on canonical results. Heap liveness, raw/failure behavior and full interpreter correctness are separate duties.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintCanonicalResult SectorLisp.WasmBridge.RepairedReader.print_result_unique
  ```

- **body_exists** — [`SectorLisp.X86.FirmwareKeyboardWholeBody.body_exists`](SectorLisp/X86/KeyboardWholeBodyKernelCheck.lean). Construct all 25 actual handler steps, decoded IP47 IRET, original entered SP and SS. Queue/service, return data, ABI and original main availability remain open.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardWholeBodyKernelCheck SectorLisp.X86.FirmwareKeyboardWholeBody.body_exists
  ```

- **first_prefix_exists** — [`SectorLisp.X86.FirmwareKeyboardFirstBoundary.first_prefix_exists`](SectorLisp/X86/KeyboardFirstBoundaryKernelCheck.lean). Construct the first outer-IRET body within 25 actual steps and retain the actual suffix to IP47. This is no service, key, ABI or complete original main availability proof.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardFirstBoundaryKernelCheck SectorLisp.X86.FirmwareKeyboardFirstBoundary.first_prefix_exists
  ```

- **first_body_exists** — [`SectorLisp.X86.FirmwareKeyboardFirstBoundary.first_body_exists`](SectorLisp/X86/KeyboardFirstBoundaryKernelCheck.lean). Construct the first outer-IRET body within 25 actual steps and retain the actual suffix to IP47. This is no service, key, ABI or complete original main availability proof.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardFirstBoundaryKernelCheck SectorLisp.X86.FirmwareKeyboardFirstBoundary.first_body_exists
  ```

### Original 8086 actual keyboard service and return

- **site_step** — [`SectorLisp.X86.FirmwareKeyboardSiteProgress.site_step`](SectorLisp/X86/KeyboardSiteProgressKernelCheck.lean). Every actual non-IRET site advances to the next handler site and retains CS/SS, for all AF choices.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardSiteProgressKernelCheck SectorLisp.X86.FirmwareKeyboardSiteProgress.site_step
  ```

- **site_code** — [`SectorLisp.X86.FirmwareKeyboardSiteMemory.site_code`](SectorLisp/X86/KeyboardSiteMemoryKernelCheck.lean). Every actual handler step preserves loaded code under concrete stack/private-store segment conditions.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardSiteMemoryKernelCheck SectorLisp.X86.FirmwareKeyboardSiteMemory.site_code
  ```

- **PlainSteps.first_body** — [`SectorLisp.X86.FirmwareKeyboardPhase.PlainSteps.first_body`](SectorLisp/X86/KeyboardPhaseKernelCheck.lean). An actual path with no earlier IRET reaches its first outer IRET; this is a path conversion lemma.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardPhaseKernelCheck SectorLisp.X86.FirmwareKeyboardPhase.PlainSteps.first_body
  ```

- **phase_plain** — [`SectorLisp.X86.FirmwareKeyboardPhase.phase_plain`](SectorLisp/X86/KeyboardPhaseConversionKernelCheck.lean). Convert actual finite instruction fragments to paths with no earlier IRET, preserving handler code and concrete segments.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardPhaseConversionKernelCheck SectorLisp.X86.FirmwareKeyboardPhase.phase_plain
  ```

- **site_frame** — [`SectorLisp.X86.FirmwareKeyboardSiteFrame.site_frame`](SectorLisp/X86/KeyboardSiteFrameKernelCheck.lean). Every actual non-IRET site preserves registers other than AX/SI/SP, segments other than DS, and DF, for all AF choices.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardSiteFrameKernelCheck SectorLisp.X86.FirmwareKeyboardSiteFrame.site_frame
  ```

- **phase_frame** — [`SectorLisp.X86.FirmwareKeyboardPhase.phase_frame`](SectorLisp/X86/KeyboardPhaseFrameKernelCheck.lean). Compose the per-instruction register, segment and DF frame across exact-site actual CPU fragments.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardPhaseFrameKernelCheck SectorLisp.X86.FirmwareKeyboardPhase.phase_frame
  ```

- **site_input_ram** — [`SectorLisp.X86.FirmwareKeyboardInputRam.site_input_ram`](SectorLisp/X86/KeyboardInputRamKernelCheck.lean). Actual handler stores cannot modify the input region under concrete stack/private-DS conditions.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardInputRamKernelCheck SectorLisp.X86.FirmwareKeyboardInputRam.site_input_ram
  ```

- **private_input_exists** — [`SectorLisp.X86.FirmwareKeyboardInputPrivatePrefix.private_input_exists`](SectorLisp/X86/KeyboardInputPrivatePrefixKernelCheck.lean). Construct the six-step real input load/private-DS restoration; key and cursor are read from actual RAM.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardInputPrivatePrefixKernelCheck SectorLisp.X86.FirmwareKeyboardInputPrivatePrefix.private_input_exists
  ```

- **private_saved** — [`SectorLisp.X86.FirmwareKeyboardInputSavedRam.private_saved`](SectorLisp/X86/KeyboardInputSavedRamKernelCheck.lean). Track actual input and saved-SI RAM through segment loading, stack stores and cursor/key commits; no future CPU result is supplied.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardInputSavedRamKernelCheck SectorLisp.X86.FirmwareKeyboardInputSavedRam.private_saved
  ```

- **segment_input_read** — [`SectorLisp.X86.FirmwareKeyboardInputSavedRam.segment_input_read`](SectorLisp/X86/KeyboardInputSavedRamKernelCheck.lean). Track actual input and saved-SI RAM through segment loading, stack stores and cursor/key commits; no future CPU result is supplied.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardInputSavedRamKernelCheck SectorLisp.X86.FirmwareKeyboardInputSavedRam.segment_input_read
  ```

- **input_private_word** — [`SectorLisp.X86.FirmwareKeyboardInputSavedRam.input_private_word`](SectorLisp/X86/KeyboardInputSavedRamKernelCheck.lean). Track actual input and saved-SI RAM through segment loading, stack stores and cursor/key commits; no future CPU result is supplied.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardInputSavedRamKernelCheck SectorLisp.X86.FirmwareKeyboardInputSavedRam.input_private_word
  ```

- **commit_saved** — [`SectorLisp.X86.FirmwareKeyboardInputSavedRam.commit_saved`](SectorLisp/X86/KeyboardInputSavedRamKernelCheck.lean). Track actual input and saved-SI RAM through segment loading, stack stores and cursor/key commits; no future CPU result is supplied.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardInputSavedRamKernelCheck SectorLisp.X86.FirmwareKeyboardInputSavedRam.commit_saved
  ```

- **boot_store** — [`SectorLisp.X86.FirmwareKeyboardBootFrame.boot_store`](SectorLisp/X86/KeyboardBootFrameKernelCheck.lean). Preserve low-memory bytes outside the one temporary boot word and derive preserved saved CS/FLAGS reads with explicit stack bounds.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardBootFrameKernelCheck SectorLisp.X86.FirmwareKeyboardBootFrame.boot_store
  ```

- **private_store** — [`SectorLisp.X86.FirmwareKeyboardBootFrame.private_store`](SectorLisp/X86/KeyboardBootFrameKernelCheck.lean). Preserve low-memory bytes outside the one temporary boot word and derive preserved saved CS/FLAGS reads with explicit stack bounds.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardBootFrameKernelCheck SectorLisp.X86.FirmwareKeyboardBootFrame.private_store
  ```

- **saved_word** — [`SectorLisp.X86.FirmwareKeyboardBootFrame.saved_word`](SectorLisp/X86/KeyboardBootFrameKernelCheck.lean). Preserve low-memory bytes outside the one temporary boot word and derive preserved saved CS/FLAGS reads with explicit stack bounds.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardBootFrameKernelCheck SectorLisp.X86.FirmwareKeyboardBootFrame.saved_word
  ```

- **private_input_memory_exists** — [`SectorLisp.X86.FirmwareKeyboardInputPrivateMemory.private_input_memory_exists`](SectorLisp/X86/KeyboardInputPrivateMemoryKernelCheck.lean). Construct the six-step input prefix with its exact stack writes and saved-SI RAM preservation.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardInputPrivateMemoryKernelCheck SectorLisp.X86.FirmwareKeyboardInputPrivateMemory.private_input_memory_exists
  ```

- **body_return_frame_exists** — [`SectorLisp.X86.FirmwareKeyboardBodyReturnFrame.body_return_frame_exists`](SectorLisp/X86/KeyboardBodyReturnFrameKernelCheck.lean). Construct all25 actual steps, first-boundary conversion, preserved registers/stack RAM, return IP100 and AX from the entry input cursor. Requires loaded handler, concrete segments, DF=false and finite stack bounds.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardBodyReturnFrameKernelCheck SectorLisp.X86.FirmwareKeyboardBodyReturnFrame.body_return_frame_exists
  ```

- **actual_return** — [`SectorLisp.X86.FirmwareKeyboardActualReturn.actual_return`](SectorLisp/X86/KeyboardActualReturnKernelCheck.lean). Construct the complete26-step handler plus IRET, reading returned CS/DS/FLAGS from the preserved actual stack. No queue service is assumed.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardActualReturnKernelCheck SectorLisp.X86.FirmwareKeyboardActualReturn.actual_return
  ```

- **word_bytes** — [`SectorLisp.X86.FirmwareKeyboardSavedBytes.word_bytes`](SectorLisp/X86/KeyboardSavedBytesKernelCheck.lean). A16-bit little-endian RAM read uniquely determines its two8-bit bytes, enabling exact saved-IP/CS byte frames.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardSavedBytesKernelCheck SectorLisp.X86.FirmwareKeyboardSavedBytes.word_bytes
  ```

- **interrupt_cursor** — [`SectorLisp.X86.FirmwareKeyboardInterruptInputRam.interrupt_cursor`](SectorLisp/X86/KeyboardInterruptInputRamKernelCheck.lean). The original INT stores preserve the private cursor and all input words; only the concrete stack segment is required.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardInterruptInputRamKernelCheck SectorLisp.X86.FirmwareKeyboardInterruptInputRam.interrupt_cursor
  ```

- **interrupt_input** — [`SectorLisp.X86.FirmwareKeyboardInterruptInputRam.interrupt_input`](SectorLisp/X86/KeyboardInterruptInputRamKernelCheck.lean). The original INT stores preserve the private cursor and all input words; only the concrete stack segment is required.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardInterruptInputRamKernelCheck SectorLisp.X86.FirmwareKeyboardInterruptInputRam.interrupt_input
  ```

- **original_abi_exists** — [`SectorLisp.X86.FirmwareKeyboardOriginalAbi.original_abi_exists`](SectorLisp/X86/KeyboardOriginalAbiKernelCheck.lean). Derive the original INT25-step first body and independent full keyboard ABI. AX equals the call-entry input word; loaded handler/vector, original layout/segments and a valid saved flag image are explicit.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardOriginalAbiKernelCheck SectorLisp.X86.FirmwareKeyboardOriginalAbi.original_abi_exists
  ```

- **original_service_exists** — [`SectorLisp.X86.FirmwareKeyboardOriginalService.original_service_exists`](SectorLisp/X86/KeyboardOriginalServiceKernelCheck.lean). Derive the original actual body, full ABI and queue service from an available queue head matching the call-entry RAM word. Global queue/environment transport remains open.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardOriginalServiceKernelCheck SectorLisp.X86.FirmwareKeyboardOriginalService.original_service_exists
  ```

- **original_call_exists** — [`SectorLisp.X86.FirmwareKeyboardOriginalCall.original_call_exists`](SectorLisp/X86/KeyboardOriginalCallKernelCheck.lean). Decode INT98 from the fixed interpreter binary and construct the complete27-step call, actual BIOS event, queue update and GetTokenKeyboardPost. Requires the explicit initial queue/RAM, firmware/vector/layout and AH0 conditions; this is not complete interpreter correctness.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardOriginalCallKernelCheck SectorLisp.X86.FirmwareKeyboardOriginalCall.original_call_exists
  ```

## WASM derived atom widths through READ and all18 Eval

These source invariants retain the existing named semantics and both mixed GC orders. They do not establish source annotation/certificate existence, raw field/failure coverage or full interpreter correctness.

- **record_atomic_field_widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_atomic_field_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordAtomWidth.lean). Derive atomic keys and child widths from actual unsigned record half-words; raw cell/invalid fields remain outside this partial interface.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_atomic_field_widths
  ```

- **fetch_result_widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.fetch_result_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordAtomWidth.lean). Every successful source fetch has narrowed children under heap atom widths, field widths, live-heap validity and the explicit next <= 8192 cell bound.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.fetch_result_widths
  ```

- **intern_offsets** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.intern_offsets`](wasm-interpreter-proof/SectorLispWasm/RepairedReadAtomWidth.lean). First-match Intern preserves record offsets below its frontier and returns an offset below the new frontier; no name uniqueness or machine run is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.intern_offsets
  ```

- **heap_atom_widths_write** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.heap_atom_widths_write`](wasm-interpreter-proof/SectorLispWasm/RepairedReadAtomWidth.lean). Actual immutable cons allocation preserves atom payload widths when both child atoms fit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.heap_atom_widths_write
  ```

- **read_atom_widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_atom_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedReadAtomWidth.lean). Every finite original READ branch derives record-offset, heap-atom and returned-atom widths under initial table/heap invariants and final frontier <= 32768.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_atom_widths
  ```

- **initial_record_offsets** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.initial_record_offsets`](wasm-interpreter-proof/SectorLispWasm/RepairedReadAtomWidth.lean). The complete shipped ordered records, including instruction-byte names and appended LAMBDA, lie below the actual initial frontier.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.initial_record_offsets
  ```

- **initialized_read_atom_widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.initialized_read_atom_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedReadAtomWidth.lean). Successful READ from the actual shipped source state derives heap/result atom widths under the final finite name-space bound.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.initialized_read_atom_widths
  ```

- **read_fields_atom_widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_fields_atom_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedReadAtomWidth.lean). Corrected READ refresh retains derived heap/result widths and derives its atomic fields from concrete record bytes.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_fields_atom_widths
  ```

- **copy_atom_widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.copy_atom_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedGcAtomWidth.lean). Every successful executable car-first copy derives heap/root atom widths from source and destination widths.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedGcAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.copy_atom_widths
  ```

- **compact_heap_atom_widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.compact_heap_atom_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedGcAtomWidth.lean). Real compaction renumbers cell identities while preserving every atom payload width.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedGcAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.compact_heap_atom_widths
  ```

- **gc_atom_widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.gc_atom_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedGcAtomWidth.lean). Original car-first collection derives compacted heap/root atom widths; post-GC width is not a premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedGcAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.gc_atom_widths
  ```

- **logical_gc_atom_widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.logical_gc_atom_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedGcAtomWidth.lean). Both recursive orders, independently selected at nested cells, preserve atom widths without equating cell identities.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedGcAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.logical_gc_atom_widths
  ```

- **mixed_gc_atom_widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.mixed_gc_atom_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedGcAtomWidth.lean). The full original mixed-order collection and compaction preserve heap/root atom widths, with no car-first restriction.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedGcAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.mixed_gc_atom_widths
  ```

- **fetch_atom_widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.fetch_atom_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordBindingWidth.lean). Every successful source fetch derives child atom widths from the actual heap or concrete atomic field map.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordBindingWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.fetch_atom_widths
  ```

- **assoc_atom_width** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.assoc_atom_width`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordBindingWidth.lean). Every finite original association lookup derives the result atom width from heap field widths.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordBindingWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.assoc_atom_width
  ```

- **pairlis_atom_widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.pairlis_atom_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordBindingWidth.lean). Original Pairlis derives both allocation widths from actual parameter/argument fetches and the current environment width.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordBindingWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.pairlis_atom_widths
  ```

- **record_named_read_atom_widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_named_read_atom_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordBindingWidth.lean). The exact existing named READ witness supplies its table; finite parsing derives heap/result widths and refreshed field widths under the final name-space bound.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordBindingWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_named_read_atom_widths
  ```

- **record_named_print_atom_widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_named_print_atom_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordBindingWidth.lean). PRINT preserves heap/fields and derives returned atom width from its existing raw-result guard; PRINT is not normalized to NIL.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordBindingWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_named_print_atom_widths
  ```

- **record_eval_atom_widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_eval_atom_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvalAtomWidth.lean). All18 existing named Eval/Evlis/Evcon/Apply constructors derive heap, atomic-field and result atom widths under initial width/table invariants and final frontier <= 32768. Exact mixed GC and source names are retained; annotation and machine-certificate existence remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvalAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_eval_atom_widths
  ```

- **record_parsed_eval_atom_widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_parsed_eval_atom_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordEvalAtomWidth.lean). Actual shipped outer corrected READ establishes the width inputs to all18 named Eval(root,NIL); only the final finite name-space bound is supplied. Whole-scope metadata/machine resources, raw fields/failures and full correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordEvalAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_parsed_eval_atom_widths
  ```

## WASM original mixed-order source heap invariants

These are original mixed-order source invariants. They do not establish machine simulation or whole-scope source annotation/certificate existence.

- **MixedGC.logical_gc_summary** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.MixedGC.logical_gc_summary`](wasm-interpreter-proof/SectorLispWasm/RepairedMixedGcHeapInvariant.lean). Every original logical collection, including independently mixed nested orders, derives heap validity, old identities, finite tree representation and allocation bounds from the initial invariant and represented source root.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedMixedGcHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.MixedGC.logical_gc_summary
  ```

- **MixedGC.heapCollect_valid** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.MixedGC.heapCollect_valid`](wasm-interpreter-proof/SectorLispWasm/RepairedMixedGcHeapInvariant.lean). Original mixed-order collection and real compaction preserve valid allocation, a live root, old identities and the same finite represented tree; initial heap validity, saved-mark order and root liveness remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedMixedGcHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.MixedGC.heapCollect_valid
  ```

- **RecordMixedHeap.eval_heap** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordMixedHeap.eval_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordMixedEvalHeapInvariant.lean). All18 original source constructors with corrected READ derive heap validity, result liveness, initial-prefix preservation and atom-valued fields. The original mixed-order collection is retained; initial heap validity, atomic atoms and a live environment are explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordMixedEvalHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordMixedHeap.eval_heap
  ```

- **RecordMixedHeap.evlis_heap** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordMixedHeap.evlis_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordMixedEvalHeapInvariant.lean). All18 original source constructors with corrected READ derive heap validity, result liveness, initial-prefix preservation and atom-valued fields. The original mixed-order collection is retained; initial heap validity, atomic atoms and a live environment are explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordMixedEvalHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordMixedHeap.evlis_heap
  ```

- **RecordMixedHeap.evcon_heap** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordMixedHeap.evcon_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordMixedEvalHeapInvariant.lean). All18 original source constructors with corrected READ derive heap validity, result liveness, initial-prefix preservation and atom-valued fields. The original mixed-order collection is retained; initial heap validity, atomic atoms and a live environment are explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordMixedEvalHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordMixedHeap.evcon_heap
  ```

- **RecordMixedHeap.apply_heap** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordMixedHeap.apply_heap`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordMixedEvalHeapInvariant.lean). All18 original source constructors with corrected READ derive heap validity, result liveness, initial-prefix preservation and atom-valued fields. The original mixed-order collection is retained; initial heap validity, atomic atoms and a live environment are explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordMixedEvalHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.RecordMixedHeap.apply_heap
  ```

- **record_parsed_source_invariants** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_parsed_source_invariants`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordMixedParsedInvariant.lean). Actual shipped outer READ and all18 original mixed-order named Eval(root,NIL) derive post-heap validity, a live result, atom widths and a finite represented tree. Final name-space bound and existing exact named source derivation are explicit; source annotation/certificate existence and machine correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordMixedParsedInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_parsed_source_invariants
  ```

## Original 8086 protected memory and guarded keyboard availability

These constructed firmware results supply the existing guarded keyboard interface. Initial RAM/queue compatibility remains explicit; global compatibility transport and complete usable original interpreter correctness are not established.

- **site_memory** — [`SectorLisp.X86.FirmwareKeyboardProtectedMemory.site_memory`](SectorLisp/X86/KeyboardProtectedMemoryKernelCheck.lean). Every actual non-IRET instruction preserves addresses outside the full boot write interval and three private scratch words, for all AF choices. Both firmware images, IVT and input RAM are covered; actual loaded code and private-store segment conditions are explicit.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardProtectedMemoryKernelCheck SectorLisp.X86.FirmwareKeyboardProtectedMemory.site_memory
  ```

- **phase_protected** — [`SectorLisp.X86.FirmwareKeyboardPhaseProtected.phase_protected`](SectorLisp/X86/KeyboardPhaseProtectedMemoryKernelCheck.lean). Every finite exact-site actual phase composes protected-byte preservation with code/segment preservation and a path with no earlier IRET.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardPhaseProtectedMemoryKernelCheck SectorLisp.X86.FirmwareKeyboardPhaseProtected.phase_protected
  ```

- **body_return_protected_exists** — [`SectorLisp.X86.FirmwareKeyboardBodyProtectedFrame.body_return_protected_exists`](SectorLisp/X86/KeyboardBodyProtectedFrameKernelCheck.lean). Construct all25 actual handler instructions, input-word result, saved return frame, register preservation and protected bytes. No completed body or desired RAM output is assumed.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardBodyProtectedFrameKernelCheck SectorLisp.X86.FirmwareKeyboardBodyProtectedFrame.body_return_protected_exists
  ```

- **original_protected_abi_exists** — [`SectorLisp.X86.FirmwareKeyboardOriginalProtectedAbi.original_protected_abi_exists`](SectorLisp/X86/KeyboardOriginalProtectedAbiKernelCheck.lean). Original INT plus constructed25-step body derives the independent full keyboard ABI, call-entry input word and protected memory under loaded vector/handler, original layout/segments and a valid saved flag image.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardOriginalProtectedAbiKernelCheck SectorLisp.X86.FirmwareKeyboardOriginalProtectedAbi.original_protected_abi_exists
  ```

- **original_witness_exists** — [`SectorLisp.X86.FirmwareKeyboardOriginalAvailability.original_witness_exists`](SectorLisp/X86/KeyboardOriginalAvailabilityKernelCheck.lean). Construct the exact original-main guarded keyboard witness from actual body, ABI, service and protected memory. Initial queue-head RAM compatibility and loaded firmware are explicit. Canonical FLAGS is an allowed model witness, not a physical reserved-bit assertion.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardOriginalAvailabilityKernelCheck SectorLisp.X86.FirmwareKeyboardOriginalAvailability.original_witness_exists
  ```

- **original_keyboard_availability** — [`SectorLisp.X86.FirmwareKeyboardOriginalAvailability.original_keyboard_availability`](SectorLisp/X86/KeyboardOriginalAvailabilityKernelCheck.lean). Derive the exact guarded keyboard availability interface from loaded vector/handler and current queue-head RAM compatibility. Global CPU/service transport, following queue entries and complete original main correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardOriginalAvailabilityKernelCheck SectorLisp.X86.FirmwareKeyboardOriginalAvailability.original_keyboard_availability
  ```

## Original 8086 keyboard queue preservation

- **queue_tail** — [`SectorLisp.X86.FirmwareKeyboardQueueRam.queue_tail`](SectorLisp/X86/KeyboardQueueRamKernelCheck.lean). Whole-queue RAM compatibility advances to the tail at cursor+2, including16-bit wraparound.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardQueueRamKernelCheck SectorLisp.X86.FirmwareKeyboardQueueRam.queue_tail
```

- **queue_cpu** — [`SectorLisp.X86.FirmwareKeyboardQueueRam.queue_cpu`](SectorLisp/X86/KeyboardQueueRamKernelCheck.lean). Loaded vector, handler and whole queue are preserved by an actual outside-interpreter write frame. No claim about unrestricted CPU writes.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardQueueRamKernelCheck SectorLisp.X86.FirmwareKeyboardQueueRam.queue_cpu
```

- **queue_implies_head** — [`SectorLisp.X86.FirmwareKeyboardQueueRam.queue_implies_head`](SectorLisp/X86/KeyboardQueueRamKernelCheck.lean). Whole-queue RAM compatibility supplies the initial current-head predicate used by guarded keyboard availability.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardQueueRamKernelCheck SectorLisp.X86.FirmwareKeyboardQueueRam.queue_implies_head
```

- **queue_after_keyboard** — [`SectorLisp.X86.FirmwareKeyboardQueueRam.queue_after_keyboard`](SectorLisp/X86/KeyboardQueueRamKernelCheck.lean). Protected firmware/input bytes and a separately proved private-cursor increment preserve the entire remaining queue.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardQueueRamKernelCheck SectorLisp.X86.FirmwareKeyboardQueueRam.queue_after_keyboard
```

- **body_return_cursor_exists** — [`SectorLisp.X86.FirmwareKeyboardBodyCursor.body_return_cursor_exists`](SectorLisp/X86/KeyboardBodyCursorKernelCheck.lean). Construct the actual25-step body and derive private cursor+2 together with the protected frame and previous return/ABI prerequisites.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardBodyCursorKernelCheck SectorLisp.X86.FirmwareKeyboardBodyCursor.body_return_cursor_exists
```

- **original_cursor_abi_exists** — [`SectorLisp.X86.FirmwareKeyboardOriginalCursorAbi.original_cursor_abi_exists`](SectorLisp/X86/KeyboardOriginalCursorAbiKernelCheck.lean). Original INT plus actual25-step body derives full keyboard ABI, protected bytes and private cursor+2 from explicit loaded firmware/layout/segments.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardOriginalCursorAbiKernelCheck SectorLisp.X86.FirmwareKeyboardOriginalCursorAbi.original_cursor_abi_exists
```

- **original_queue_call_exists** — [`SectorLisp.X86.FirmwareKeyboardOriginalQueueCall.original_queue_call_exists`](SectorLisp/X86/KeyboardOriginalQueueCallKernelCheck.lean). Construct the actual27-step admitted keyboard call and GetToken postcondition while retaining loaded firmware and RAM compatibility with the whole remaining queue. Initial layout, code, segments, DF, AH0 and nonempty queue are explicit. Global transport of arbitrary admitted BIOS calls remains open.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardOriginalQueueCallKernelCheck SectorLisp.X86.FirmwareKeyboardOriginalQueueCall.original_queue_call_exists
```

## Original 8086 constructed firmware and main entries

- **site_action_data** — [`SectorLisp.X86.FirmwareKeyboardActionData.site_action_data`](SectorLisp/X86/KeyboardActionDataKernelCheck.lean). Every AF choice at the same decoded keyboard site retains the same registers, segments, IP, memory and DF; complete status flags are not equated.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardActionDataKernelCheck SectorLisp.X86.FirmwareKeyboardActionData.site_action_data
```

- **site_data_flags** — [`SectorLisp.X86.FirmwareKeyboardActionData.site_data_flags`](SectorLisp/X86/KeyboardActionDataKernelCheck.lean). Changing status flags while retaining DF preserves every keyboard site data result; the full flags remain in the architecture.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardActionDataKernelCheck SectorLisp.X86.FirmwareKeyboardActionData.site_data_flags
```

- **site_actions_congr** — [`SectorLisp.X86.FirmwareKeyboardActionData.site_actions_congr`](SectorLisp/X86/KeyboardActionDataKernelCheck.lean). Actual keyboard actions preserve equal observed data from equal incoming data, without an expected endpoint premise.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardActionDataKernelCheck SectorLisp.X86.FirmwareKeyboardActionData.site_actions_congr
```

- **first_iret_comparison** — [`SectorLisp.X86.FirmwareKeyboardSiteTrace.first_iret_comparison`](SectorLisp/X86/KeyboardSiteTraceKernelCheck.lean). Compare an actual labelled non-IRET path with ANY first-outer-IRET trace and derive equal counts and observed endpoints.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardSiteTraceKernelCheck SectorLisp.X86.FirmwareKeyboardSiteTrace.first_iret_comparison
```

- **phase_site_path** — [`SectorLisp.X86.FirmwareKeyboardPhaseSiteTrace.phase_site_path`](SectorLisp/X86/KeyboardPhaseSiteTraceKernelCheck.lean). Derive labelled actual site paths and code/segment/frame preservation from the existing exact-site phase conditions.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardPhaseSiteTraceKernelCheck SectorLisp.X86.FirmwareKeyboardPhaseSiteTrace.phase_site_path
```

- **body_return_site_path_exists** — [`SectorLisp.X86.FirmwareKeyboardBodySiteTrace.body_return_site_path_exists`](SectorLisp/X86/KeyboardBodySiteTraceKernelCheck.lean). Construct the actual25-step labelled keyboard body with protected bytes, private cursor increment and all prior return/ABI prerequisites.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardBodySiteTraceKernelCheck SectorLisp.X86.FirmwareKeyboardBodySiteTrace.body_return_site_path_exists
```

- **any_body_effects** — [`SectorLisp.X86.FirmwareKeyboardAnyBody.any_body_effects`](SectorLisp/X86/KeyboardAnyBodyKernelCheck.lean). Every actual initialized first-IRET keyboard body is exactly25 steps and preserves protected bytes while advancing the real private cursor by2.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardAnyBodyKernelCheck SectorLisp.X86.FirmwareKeyboardAnyBody.any_body_effects
```

- **original_any_body_effects** — [`SectorLisp.X86.FirmwareKeyboardAnyBody.original_any_body_effects`](SectorLisp/X86/KeyboardAnyBodyKernelCheck.lean). Original INT vector entry plus ANY actual first-IRET body derives protected-memory and private-cursor effects; no expected endpoint or completed service is assumed.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardAnyBodyKernelCheck SectorLisp.X86.FirmwareKeyboardAnyBody.original_any_body_effects
```

- **any_keyboard_call** — [`SectorLisp.X86.FirmwareKeyboardAnyCall.any_keyboard_call`](SectorLisp/X86/KeyboardAnyCallKernelCheck.lean). ANY admitted keyboard call under loaded firmware, full RAM queue and DF=false has27 steps and preserves whole-queue compatibility.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardAnyCallKernelCheck SectorLisp.X86.FirmwareKeyboardAnyCall.any_keyboard_call
```

- **ready_queue_cpu** — [`SectorLisp.X86.FirmwareKeyboardAnyCall.ready_queue_cpu`](SectorLisp/X86/KeyboardAnyCallKernelCheck.lean). Actual CPU steps preserve firmware, whole-queue compatibility and forward DF under the existing outside-interpreter write frame.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardAnyCallKernelCheck SectorLisp.X86.FirmwareKeyboardAnyCall.ready_queue_cpu
```

- **ready_queue_keyboard** — [`SectorLisp.X86.FirmwareKeyboardAnyCall.ready_queue_keyboard`](SectorLisp/X86/KeyboardAnyCallKernelCheck.lean). ANY admitted keyboard call preserves the same initial physical/RAM/DF compatibility for subsequent calls.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardAnyCallKernelCheck SectorLisp.X86.FirmwareKeyboardAnyCall.ready_queue_keyboard
```

- **ready_queue_availability** — [`SectorLisp.X86.FirmwareKeyboardAnyCall.ready_queue_availability`](SectorLisp/X86/KeyboardAnyCallKernelCheck.lean). Construct original-main keyboard availability from loaded firmware and whole-queue RAM compatibility.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.KeyboardAnyCallKernelCheck SectorLisp.X86.FirmwareKeyboardAnyCall.ready_queue_availability
```

- **teletype_queue** — [`SectorLisp.X86.FirmwareOriginalTransport.teletype_queue`](SectorLisp/X86/OriginalFirmwareTransportKernelCheck.lean). Under the existing IRET-only PRINT profile, ANY admitted teletype call has2 steps and preserves keyboard queue/cursor compatibility. Physical display behavior is not claimed.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.OriginalFirmwareTransportKernelCheck SectorLisp.X86.FirmwareOriginalTransport.teletype_queue
```

- **original_transport** — [`SectorLisp.X86.FirmwareOriginalTransport.original_transport`](SectorLisp/X86/OriginalFirmwareTransportKernelCheck.lean). Construct the full original-main CPU and service transport over the SAME admitted traces, all AF choices and both keyboard/teletype events. Initial keyboard and IRET-only PRINT profiles remain explicit.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.OriginalFirmwareTransportKernelCheck SectorLisp.X86.FirmwareOriginalTransport.original_transport
```

- **original_keyboard_availability** — [`SectorLisp.X86.FirmwareOriginalTransport.original_keyboard_availability`](SectorLisp/X86/OriginalFirmwareTransportKernelCheck.lean). Supply the exact original-main keyboard availability interface from the combined initial physical/RAM firmware compatibility.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.OriginalFirmwareTransportKernelCheck SectorLisp.X86.FirmwareOriginalTransport.original_keyboard_availability
```

- **original_teletype_availability** — [`SectorLisp.X86.FirmwareOriginalTransport.original_teletype_availability`](SectorLisp/X86/OriginalFirmwareTransportKernelCheck.lean). Supply the exact original-main teletype availability interface from the existing IRET-only PRINT profile and valid original request layout.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.OriginalFirmwareTransportKernelCheck SectorLisp.X86.FirmwareOriginalTransport.original_teletype_availability
```

- **fixed_binary_eval_from_initial_state** — [`SectorLisp.X86.FixedBinaryConcreteFirmware.fixed_binary_eval_from_initial_state`](SectorLisp/X86/OriginalMainFirmwareKernelCheck.lean). Construct a complete original Eval machine execution and source refinement using proved firmware transport and both availability interfaces. Initial physical/RAM compatibility, machine representation, recursive invariant and finite resource budget remain explicit. The IRET-only PRINT profile is not an arbitrary physical BIOS claim.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.OriginalMainFirmwareKernelCheck SectorLisp.X86.FixedBinaryConcreteFirmware.fixed_binary_eval_from_initial_state
```

- **fixed_binary_eval_every_actual_first_return** — [`SectorLisp.X86.FixedBinaryConcreteFirmware.fixed_binary_eval_every_actual_first_return`](SectorLisp/X86/OriginalMainFirmwareKernelCheck.lean). Every actual admitted first-return original Eval execution has the specified result, state frame and BIOS event history under the same explicit finite resources and initialized firmware profile. Generic firmware availability/transport are constructed, not premises.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.OriginalMainFirmwareKernelCheck SectorLisp.X86.FixedBinaryConcreteFirmware.fixed_binary_eval_every_actual_first_return
```

- **nonempty_compatible** — [`SectorLisp.X86.FirmwareOriginalInhabited.nonempty_compatible`](SectorLisp/X86/OriginalFirmwareInhabitedKernelCheck.lean). For every processed BIOS key, construct an initial physical memory with the exact fixed interpreter code, keyboard handler, both vectors, IRET-only PRINT profile and a nonempty compatible RAM queue. This verifies firmware-condition nonvacuity; it does not claim an arbitrary Eval resource budget exists.

```sh
lean --run scripts/CheckProof.lean root SectorLisp.X86.OriginalFirmwareInhabitedKernelCheck SectorLisp.X86.FirmwareOriginalInhabited.nonempty_compatible
```

## WASM derived word encodings

The actual WebAssembly32 memory bound and allocation history derive result and heap-field encoding. These entries cover all 18 existing named source constructors, preserving either original GC order. They do not establish source certificate existence, raw-field/failure coverage or full machine correctness.

- **live_pointer_encodable** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.live_pointer_encodable`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordWordEncoding.lean). Source word encoding derived from existing allocation/atom-width invariants and the physical WebAssembly32 memory bound. Full source certificates, raw-field/failure coverage and machine correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordWordEncoding SectorLisp.WasmBridge.RepairedReader.SourceHeap.live_pointer_encodable
```

- **heap_fields_encodable** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.heap_fields_encodable`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordWordEncoding.lean). Source word encoding derived from existing allocation/atom-width invariants and the physical WebAssembly32 memory bound. Full source certificates, raw-field/failure coverage and machine correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordWordEncoding SectorLisp.WasmBridge.RepairedReader.SourceHeap.heap_fields_encodable
```

- **fetch_fields_encodable** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.fetch_fields_encodable`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordWordEncoding.lean). Source word encoding derived from existing allocation/atom-width invariants and the physical WebAssembly32 memory bound. Full source certificates, raw-field/failure coverage and machine correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordWordEncoding SectorLisp.WasmBridge.RepairedReader.SourceHeap.fetch_fields_encodable
```

- **record_parsed_word_encodings** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_parsed_word_encodings`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordWordEncoding.lean). Source word encoding derived from existing allocation/atom-width invariants and the physical WebAssembly32 memory bound. Full source certificates, raw-field/failure coverage and machine correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordWordEncoding SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_parsed_word_encodings
```

- **scan_memory_heap_fits** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.scan_memory_heap_fits`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordWordEncoding.lean). Source word encoding derived from existing allocation/atom-width invariants and the physical WebAssembly32 memory bound. Full source certificates, raw-field/failure coverage and machine correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordWordEncoding SectorLisp.WasmBridge.RepairedReader.SourceHeap.scan_memory_heap_fits
```

- **record_parsed_result_word** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_parsed_result_word`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordWordEncoding.lean). Source word encoding derived from existing allocation/atom-width invariants and the physical WebAssembly32 memory bound. Full source certificates, raw-field/failure coverage and machine correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordWordEncoding SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_parsed_result_word
```

## WASM memory representation from source invariants

Source allocation, width and record-map invariants now construct lookup/evaluator memory and the existing record evaluator state. All18 named source branches preserve record coherence, including either original GC order. Runtime and ordered name-memory representation remain explicit; these entries do not establish their preservation at every recursive node, full source certificates or complete interpreter correctness.

- **assoc_memory_from_source** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.assoc_memory_from_source`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordMemoryFromSource.lean). Construct lookup/evaluator memory representation from source allocation and width invariants. Exact physical heap and atom-record storage, layout and scanner memory remain explicit; their preservation through execution and full source certificates are not established here.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordMemoryFromSource SectorLisp.WasmBridge.RepairedReader.SourceHeap.assoc_memory_from_source
```

- **eval_memory_from_source** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.eval_memory_from_source`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordMemoryFromSource.lean). Construct lookup/evaluator memory representation from source allocation and width invariants. Exact physical heap and atom-record storage, layout and scanner memory remain explicit; their preservation through execution and full source certificates are not established here.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordMemoryFromSource SectorLisp.WasmBridge.RepairedReader.SourceHeap.eval_memory_from_source
```

- **record_parsed_eval_memory** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_parsed_eval_memory`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordMemoryFromSource.lean). Construct lookup/evaluator memory representation from source allocation and width invariants. Exact physical heap and atom-record storage, layout and scanner memory remain explicit; their preservation through execution and full source certificates are not established here.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordMemoryFromSource SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_parsed_eval_memory
```

- **read_memory_heap_layout** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_memory_heap_layout`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordStateFromSource.lean). Derive heap layout and physical atom-record loads from actual ordered name memory, and construct the existing record evaluator state from source heap invariants. Runtime/name memory and source record coherence remain explicit; every-node preservation, source certificates and full interpreter correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordStateFromSource SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_memory_heap_layout
```

- **read_memory_atom_records** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_memory_atom_records`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordStateFromSource.lean). Derive heap layout and physical atom-record loads from actual ordered name memory, and construct the existing record evaluator state from source heap invariants. Runtime/name memory and source record coherence remain explicit; every-node preservation, source certificates and full interpreter correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordStateFromSource SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_memory_atom_records
```

- **record_state_from_source** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_state_from_source`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordStateFromSource.lean). Derive heap layout and physical atom-record loads from actual ordered name memory, and construct the existing record evaluator state from source heap invariants. Runtime/name memory and source record coherence remain explicit; every-node preservation, source certificates and full interpreter correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordStateFromSource SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_state_from_source
```

- **record_parsed_record_state** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_parsed_record_state`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordStateFromSource.lean). Initialized READ and all18 existing named Eval constructors derive heap/width invariants and final field-map coherence, then construct the common record evaluator state. Actual runtime and ordered name memory remain explicit; EvalMemory and the final atomic field map are not premises. Source annotation/certificate existence and full machine correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordStateFromSource SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_parsed_record_state
```

- **record_named_read_field_coherence** — [`SectorLisp.WasmBridge.record_named_read_field_coherence`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordFieldCoherence.lean). Corrected READ and all18 existing named source constructors derive the final record-coherent atomic map; both original GC orders are retained. No final-field or machine-run premise is supplied. Exact named-source metadata annotation and full certificates remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordFieldCoherence SectorLisp.WasmBridge.record_named_read_field_coherence
```

- **record_named_eval_field_coherence** — [`SectorLisp.WasmBridge.record_named_eval_field_coherence`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordFieldCoherence.lean). Corrected READ and all18 existing named source constructors derive the final record-coherent atomic map; both original GC orders are retained. No final-field or machine-run premise is supplied. Exact named-source metadata annotation and full certificates remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordFieldCoherence SectorLisp.WasmBridge.record_named_eval_field_coherence
```

- **record_parsed_field_coherence** — [`SectorLisp.WasmBridge.record_parsed_field_coherence`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordFieldCoherence.lean). Corrected READ and all18 existing named source constructors derive the final record-coherent atomic map; both original GC orders are retained. No final-field or machine-run premise is supplied. Exact named-source metadata annotation and full certificates remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordFieldCoherence SectorLisp.WasmBridge.record_parsed_field_coherence
```

## WASM source heap growth and copy-space bounds

Source ticks bound heap growth through all18 existing named constructors. A parent application budget supplies child and GC copy-space budgets; initial source heap invariants derive the child heap and live result. Both original GC orders remain in the source costs, while the machine-facing GC certificate explicitly requires the exact matching car-first collection. Full every-node certificate/metadata existence, raw-field/failure coverage and complete interpreter correctness remain open.

- **read_cost_heap_growth** — [`SectorLisp.WasmBridge.read_cost_heap_growth`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordHeapGrowth.lean). Source ticks derive heap growth and GC temporary copy-space bounds, retaining all18 named source constructors and both original GC orders. Full per-node resource/certificate existence, raw-field/failure coverage and complete machine correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordHeapGrowth SectorLisp.WasmBridge.read_cost_heap_growth
```

- **record_named_read_heap_growth** — [`SectorLisp.WasmBridge.record_named_read_heap_growth`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordHeapGrowth.lean). Source ticks derive heap growth and GC temporary copy-space bounds, retaining all18 named source constructors and both original GC orders. Full per-node resource/certificate existence, raw-field/failure coverage and complete machine correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordHeapGrowth SectorLisp.WasmBridge.record_named_read_heap_growth
```

- **pairlis_heap_growth** — [`SectorLisp.WasmBridge.pairlis_heap_growth`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordHeapGrowth.lean). Source ticks derive heap growth and GC temporary copy-space bounds, retaining all18 named source constructors and both original GC orders. Full per-node resource/certificate existence, raw-field/failure coverage and complete machine correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordHeapGrowth SectorLisp.WasmBridge.pairlis_heap_growth
```

- **heap_collect_copy_space** — [`SectorLisp.WasmBridge.heap_collect_copy_space`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordHeapGrowth.lean). Source ticks derive heap growth and GC temporary copy-space bounds, retaining all18 named source constructors and both original GC orders. Full per-node resource/certificate existence, raw-field/failure coverage and complete machine correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordHeapGrowth SectorLisp.WasmBridge.heap_collect_copy_space
```

- **record_named_eval_heap_growth** — [`SectorLisp.WasmBridge.record_named_eval_heap_growth`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordHeapGrowth.lean). Source ticks derive heap growth and GC temporary copy-space bounds, retaining all18 named source constructors and both original GC orders. Full per-node resource/certificate existence, raw-field/failure coverage and complete machine correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordHeapGrowth SectorLisp.WasmBridge.record_named_eval_heap_growth
```

- **record_named_evlis_heap_growth** — [`SectorLisp.WasmBridge.record_named_evlis_heap_growth`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCallHeapGrowth.lean). Derive monotone entry-to-return source heap frontiers and tick-bounded growth at recursive Evlis/Evcon/Apply entries. All existing source paths and raw PRINT results are retained; full per-node resource/certificate existence and machine correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCallHeapGrowth SectorLisp.WasmBridge.record_named_evlis_heap_growth
```

- **record_named_evcon_heap_growth** — [`SectorLisp.WasmBridge.record_named_evcon_heap_growth`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCallHeapGrowth.lean). Derive monotone entry-to-return source heap frontiers and tick-bounded growth at recursive Evlis/Evcon/Apply entries. All existing source paths and raw PRINT results are retained; full per-node resource/certificate existence and machine correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCallHeapGrowth SectorLisp.WasmBridge.record_named_evcon_heap_growth
```

- **record_named_apply_heap_growth** — [`SectorLisp.WasmBridge.record_named_apply_heap_growth`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCallHeapGrowth.lean). Derive monotone entry-to-return source heap frontiers and tick-bounded growth at recursive Evlis/Evcon/Apply entries. All existing source paths and raw PRINT results are retained; full per-node resource/certificate existence and machine correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCallHeapGrowth SectorLisp.WasmBridge.record_named_apply_heap_growth
```

- **application_gc_certificate_from_source** — [`SectorLisp.WasmBridge.application_gc_certificate_from_source`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordGcCertificate.lean). At an application GC node, derive finite result-tree representation, temporary copy-space and final source resources from source heap validity/liveness and tick budget. Exact car-first source collection, mark and atom bounds remain explicit; arbitrary mixed GC identities are not equated. No machine collection is a premise; full per-node certificate existence remains open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordGcCertificate SectorLisp.WasmBridge.application_gc_certificate_from_source
```

- **application_source_budgets** — [`SectorLisp.WasmBridge.application_source_budgets`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCallBudgets.lean). The parent application source tick budget derives child-call budgets and GC temporary/final heap bounds. The source GC certificate derives finite representation and copy capacity; exact matching car-first collection, source heap validity/result liveness and atom bound remain explicit. Full every-node source certificates and machine correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCallBudgets SectorLisp.WasmBridge.application_source_budgets
```

- **application_gc_certificate_from_call_budget** — [`SectorLisp.WasmBridge.application_gc_certificate_from_call_budget`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCallBudgets.lean). The parent application source tick budget derives child-call budgets and GC temporary/final heap bounds. The source GC certificate derives finite representation and copy capacity; exact matching car-first collection, source heap validity/result liveness and atom bound remain explicit. Full every-node source certificates and machine correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCallBudgets SectorLisp.WasmBridge.application_gc_certificate_from_call_budget
```

- **application_gc_certificate_from_entry** — [`SectorLisp.WasmBridge.application_gc_certificate_from_entry`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCallBudgets.lean). The application entry heap, atomic fields and live environment derive both child heap invariants and GC result liveness. The parent tick budget derives copy-space/resources; no post-child invariant or represented-tree premise is needed. Exact named-source metadata, matching car-first GC identity and finite parent/atom budgets remain explicit; full certificate existence is open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCallBudgets SectorLisp.WasmBridge.application_gc_certificate_from_entry
```

## WASM canonical source PRINT existence and execution

An admissible canonical live result retains the original source PRINT execution, cost, state, events and raw AX word. Its result width and the existing PRINT certificate branch are constructed; the complete Apply19 simulation has no result-width premise. Large-heap aliases need not be equal pointers. Runtime/name-memory, finite resources, full all18 source certificate existence and raw-field/failure scope remain explicit or open as described below.

- **print_pointer_canonical** — [`SectorLisp.WasmBridge.RepairedReader.print_pointer_canonical`](wasm-interpreter-proof/SectorLispWasm/RepairedPrintCanonicalSource.lean). Derive an admissible canonical source PRINT result with the same recursive execution, cost, state, events and AX word. Construct the existing PRINT source-certificate branch and full Apply19 simulation without a result-width premise. Large-heap aliases need not be equal pointers; runtime/name-memory and finite resources remain explicit. Full all18 certificate existence and raw-field/failure correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintCanonicalSource SectorLisp.WasmBridge.RepairedReader.print_pointer_canonical
```

- **print_builtin_cost_canonical** — [`SectorLisp.WasmBridge.RepairedReader.print_builtin_cost_canonical`](wasm-interpreter-proof/SectorLispWasm/RepairedPrintCanonicalSource.lean). Derive an admissible canonical source PRINT result with the same recursive execution, cost, state, events and AX word. Construct the existing PRINT source-certificate branch and full Apply19 simulation without a result-width premise. Large-heap aliases need not be equal pointers; runtime/name-memory and finite resources remain explicit. Full all18 certificate existence and raw-field/failure correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintCanonicalSource SectorLisp.WasmBridge.RepairedReader.print_builtin_cost_canonical
```

- **record_named_print_cost_canonical** — [`SectorLisp.WasmBridge.RepairedReader.record_named_print_cost_canonical`](wasm-interpreter-proof/SectorLispWasm/RepairedPrintCanonicalSource.lean). Derive an admissible canonical source PRINT result with the same recursive execution, cost, state, events and AX word. Construct the existing PRINT source-certificate branch and full Apply19 simulation without a result-width premise. Large-heap aliases need not be equal pointers; runtime/name-memory and finite resources remain explicit. Full all18 certificate existence and raw-field/failure correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintCanonicalSource SectorLisp.WasmBridge.RepairedReader.record_named_print_cost_canonical
```

- **record_apply_print_certificate_exists** — [`SectorLisp.WasmBridge.RepairedReader.record_apply_print_certificate_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedPrintCanonicalSource.lean). Derive an admissible canonical source PRINT result with the same recursive execution, cost, state, events and AX word. Construct the existing PRINT source-certificate branch and full Apply19 simulation without a result-width premise. Large-heap aliases need not be equal pointers; runtime/name-memory and finite resources remain explicit. Full all18 certificate existence and raw-field/failure correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintCanonicalSource SectorLisp.WasmBridge.RepairedReader.record_apply_print_certificate_exists
```

- **record_named_print_simulation_canonical** — [`SectorLisp.WasmBridge.RepairedReader.record_named_print_simulation_canonical`](wasm-interpreter-proof/SectorLispWasm/RepairedPrintCanonicalSource.lean). Derive an admissible canonical source PRINT result with the same recursive execution, cost, state, events and AX word. Construct the existing PRINT source-certificate branch and full Apply19 simulation without a result-width premise. Large-heap aliases need not be equal pointers; runtime/name-memory and finite resources remain explicit. Full all18 certificate existence and raw-field/failure correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintCanonicalSource SectorLisp.WasmBridge.RepairedReader.record_named_print_simulation_canonical
```

## WASM corrected READ source certificate existence

Finite corrected READ derives its exact named source cost and READ certificate branch. Source tick growth supplies the final heap bound. Source metadata boundary, dispatch/fetch and finite heap/atom budgets remain explicit; a post-READ heap bound or successful machine run is not assumed. Full every-node source certificate/metadata existence and raw-field/failure coverage remain open.

- **record_named_read_cost_from_fields** — [`SectorLisp.WasmBridge.record_named_read_cost_from_fields`](wasm-interpreter-proof/SectorLispWasm/RepairedReadSourceCertificate.lean). Finite corrected READ derives its exact named source cost and existing READ certificate branch. Source tick growth derives the final heap bound; source metadata boundary, dispatch/fetch, finite heap budget and final atom bound remain explicit. No post-READ heap bound or machine run is assumed; full every-node certificate/metadata existence and raw-field/failure correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadSourceCertificate SectorLisp.WasmBridge.record_named_read_cost_from_fields
```

- **record_apply_read_certificate** — [`SectorLisp.WasmBridge.record_apply_read_certificate`](wasm-interpreter-proof/SectorLispWasm/RepairedReadSourceCertificate.lean). Finite corrected READ derives its exact named source cost and existing READ certificate branch. Source tick growth derives the final heap bound; source metadata boundary, dispatch/fetch, finite heap budget and final atom bound remain explicit. No post-READ heap bound or machine run is assumed; full every-node certificate/metadata existence and raw-field/failure correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadSourceCertificate SectorLisp.WasmBridge.record_apply_read_certificate
```

- **finite_read_source_certificate** — [`SectorLisp.WasmBridge.finite_read_source_certificate`](wasm-interpreter-proof/SectorLispWasm/RepairedReadSourceCertificate.lean). Finite corrected READ derives its exact named source cost and existing READ certificate branch. Source tick growth derives the final heap bound; source metadata boundary, dispatch/fetch, finite heap budget and final atom bound remain explicit. No post-READ heap bound or machine run is assumed; full every-node certificate/metadata existence and raw-field/failure correctness remain open.

```sh
lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadSourceCertificate SectorLisp.WasmBridge.finite_read_source_certificate
```

### WASM recursive source node resource construction

- **record eval node resources** — [`SectorLisp.WasmBridge.record_eval_node_resources`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNodeResources.lean). The Eval entry cost and final name frontier derive both endpoint resources; no final heap-resource premise. Exact existing named source annotations and finite parent heap/final atom bounds remain explicit. These are resource construction theorems, not complete source-certificate existence or machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNodeResources SectorLisp.WasmBridge.record_eval_node_resources
  ```

- **record evlis node resources** — [`SectorLisp.WasmBridge.record_evlis_node_resources`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNodeResources.lean). The Evlis entry cost and final name frontier derive both endpoint resources; no final heap-resource premise. Exact existing named source annotations and finite parent heap/final atom bounds remain explicit. These are resource construction theorems, not complete source-certificate existence or machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNodeResources SectorLisp.WasmBridge.record_evlis_node_resources
  ```

- **record evcon node resources** — [`SectorLisp.WasmBridge.record_evcon_node_resources`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNodeResources.lean). The Evcon entry cost and final name frontier derive both endpoint resources; no final heap-resource premise. Exact existing named source annotations and finite parent heap/final atom bounds remain explicit. These are resource construction theorems, not complete source-certificate existence or machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNodeResources SectorLisp.WasmBridge.record_evcon_node_resources
  ```

- **record apply node resources** — [`SectorLisp.WasmBridge.record_apply_node_resources`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNodeResources.lean). The Apply entry cost and final name frontier derive both endpoint resources; no final heap-resource premise. Exact existing named source annotations and finite parent heap/final atom bounds remain explicit. These are resource construction theorems, not complete source-certificate existence or machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNodeResources SectorLisp.WasmBridge.record_apply_node_resources
  ```

- **evlis cons source resources** — [`SectorLisp.WasmBridge.evlis_cons_source_resources`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNodeResources.lean). The Evlis parent cost derives both child budgets, the intermediate name bound, both child resources and the final allocation resource. Exact existing named source annotations and finite parent heap/final atom bounds remain explicit. These are resource construction theorems, not complete source-certificate existence or machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNodeResources SectorLisp.WasmBridge.evlis_cons_source_resources
  ```

- **evcon selected source resources** — [`SectorLisp.WasmBridge.evcon_selected_source_resources`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNodeResources.lean). The selected Evcon parent cost derives both actual Eval child budgets, their name bounds and return resources. Exact existing named source annotations and finite parent heap/final atom bounds remain explicit. These are resource construction theorems, not complete source-certificate existence or machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNodeResources SectorLisp.WasmBridge.evcon_selected_source_resources
  ```

- **evcon skipped source resources** — [`SectorLisp.WasmBridge.evcon_skipped_source_resources`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNodeResources.lean). The skipped Evcon parent cost derives the actual Eval/Evcon child budgets, intermediate name bound and return resources. Exact existing named source annotations and finite parent heap/final atom bounds remain explicit. These are resource construction theorems, not complete source-certificate existence or machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNodeResources SectorLisp.WasmBridge.evcon_skipped_source_resources
  ```

- **anonymous apply source resources** — [`SectorLisp.WasmBridge.anonymous_apply_source_resources`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNodeResources.lean). The anonymous Apply parent cost derives the Pairlis binding frontier, body budget, binding-state resource and final body resource. Exact existing named source annotations and finite parent heap/final atom bounds remain explicit. These are resource construction theorems, not complete source-certificate existence or machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNodeResources SectorLisp.WasmBridge.anonymous_apply_source_resources
  ```

- **application child source resources** — [`SectorLisp.WasmBridge.application_child_source_resources`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordNodeResources.lean). The application parent cost and final name bound derive both child return resources and the collected-state resource; exact GC compatibility is a separate duty. Exact existing named source annotations and finite parent heap/final atom bounds remain explicit. These are resource construction theorems, not complete source-certificate existence or machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordNodeResources SectorLisp.WasmBridge.application_child_source_resources
  ```

### WASM carried source annotation existence

- **Eval carried source specification** — [`SectorLisp.WasmBridge.RecordConcrete.Eval`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordConcreteSource.lean). Specification definition. All18 concrete source rules reuse RuntimeEvalState, exact original saved-tail/refetch/Pairlis transitions and car-first GC; READ uses the corrected atom-valued full boundary. The current source state carries records/frontier through every recursive call. This is not complete machine/raw-field/failure correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordConcreteSource SectorLisp.WasmBridge.RecordConcrete.Eval
  ```

- **Evlis carried source specification** — [`SectorLisp.WasmBridge.RecordConcrete.Evlis`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordConcreteSource.lean). Specification definition. All18 concrete source rules reuse RuntimeEvalState, exact original saved-tail/refetch/Pairlis transitions and car-first GC; READ uses the corrected atom-valued full boundary. The current source state carries records/frontier through every recursive call. This is not complete machine/raw-field/failure correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordConcreteSource SectorLisp.WasmBridge.RecordConcrete.Evlis
  ```

- **Evcon carried source specification** — [`SectorLisp.WasmBridge.RecordConcrete.Evcon`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordConcreteSource.lean). Specification definition. All18 concrete source rules reuse RuntimeEvalState, exact original saved-tail/refetch/Pairlis transitions and car-first GC; READ uses the corrected atom-valued full boundary. The current source state carries records/frontier through every recursive call. This is not complete machine/raw-field/failure correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordConcreteSource SectorLisp.WasmBridge.RecordConcrete.Evcon
  ```

- **Apply carried source specification** — [`SectorLisp.WasmBridge.RecordConcrete.Apply`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordConcreteSource.lean). Specification definition. All18 concrete source rules reuse RuntimeEvalState, exact original saved-tail/refetch/Pairlis transitions and car-first GC; READ uses the corrected atom-valued full boundary. The current source state carries records/frontier through every recursive call. This is not complete machine/raw-field/failure correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordConcreteSource SectorLisp.WasmBridge.RecordConcrete.Apply
  ```

- **eval annotation** — [`SectorLisp.WasmBridge.RecordConcrete.eval_annotation`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordConcreteAnnotation.lean). Every finite derivation of the corrected carried-state source interface, including exact decoded raw AX PRINT results, constructs exact existing named cost, source state, returned pointer, events and before/after records. No named annotation, cost, resource or machine run is assumed. This covers all18 source constructors via the four kernel recursors; arbitrary existential metadata and raw-field/failure/full machine completeness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordConcreteAnnotation SectorLisp.WasmBridge.RecordConcrete.eval_annotation
  ```

- **evlis annotation** — [`SectorLisp.WasmBridge.RecordConcrete.evlis_annotation`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordConcreteAnnotation.lean). Every finite derivation of the corrected carried-state source interface, including exact decoded raw AX PRINT results, constructs exact existing named cost, source state, returned pointer, events and before/after records. No named annotation, cost, resource or machine run is assumed. This covers all18 source constructors via the four kernel recursors; arbitrary existential metadata and raw-field/failure/full machine completeness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordConcreteAnnotation SectorLisp.WasmBridge.RecordConcrete.evlis_annotation
  ```

- **evcon annotation** — [`SectorLisp.WasmBridge.RecordConcrete.evcon_annotation`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordConcreteAnnotation.lean). Every finite derivation of the corrected carried-state source interface, including exact decoded raw AX PRINT results, constructs exact existing named cost, source state, returned pointer, events and before/after records. No named annotation, cost, resource or machine run is assumed. This covers all18 source constructors via the four kernel recursors; arbitrary existential metadata and raw-field/failure/full machine completeness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordConcreteAnnotation SectorLisp.WasmBridge.RecordConcrete.evcon_annotation
  ```

- **apply annotation** — [`SectorLisp.WasmBridge.RecordConcrete.apply_annotation`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordConcreteAnnotation.lean). Every finite derivation of the corrected carried-state source interface, including exact decoded raw AX PRINT results, constructs exact existing named cost, source state, returned pointer, events and before/after records. No named annotation, cost, resource or machine run is assumed. This covers all18 source constructors via the four kernel recursors; arbitrary existential metadata and raw-field/failure/full machine completeness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordConcreteAnnotation SectorLisp.WasmBridge.RecordConcrete.apply_annotation
  ```

### WASM exact raw AX PRINT decoding

- **decode print word fits** — [`SectorLisp.WasmBridge.RepairedReader.decode_print_word_fits`](wasm-interpreter-proof/SectorLispWasm/RepairedPrintWordDecode.lean). Every 16-bit decoder result fits the existing canonical PRINT width; this alone is not an encoding round-trip or liveness theorem. Full certificate construction, arbitrary older metadata/mixed-order witness equality, raw-field/failure and full machine correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintWordDecode SectorLisp.WasmBridge.RepairedReader.decode_print_word_fits
  ```

- **decode print pointer** — [`SectorLisp.WasmBridge.RepairedReader.decode_print_pointer`](wasm-interpreter-proof/SectorLispWasm/RepairedPrintWordDecode.lean). Every valid original AX alias decodes to the unique canonical live pointer in the same heap, preserving the exact AX word. No global heap-window restriction or result-fit premise. Full certificate construction, arbitrary older metadata/mixed-order witness equality, raw-field/failure and full machine correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintWordDecode SectorLisp.WasmBridge.RepairedReader.decode_print_pointer
  ```

- **print builtin word decode** — [`SectorLisp.WasmBridge.RepairedReader.print_builtin_word_decode`](wasm-interpreter-proof/SectorLispWasm/RepairedPrintWordDecode.lean). The decoded result is admitted by the exact original PRINT source execution/cost/state/events; its width is derived. No result-fit, machine-run or post-state premise. Full certificate construction, arbitrary older metadata/mixed-order witness equality, raw-field/failure and full machine correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintWordDecode SectorLisp.WasmBridge.RepairedReader.print_builtin_word_decode
  ```

- **word fits** — [`SectorLisp.WasmBridge.RecordConcrete.PrintEffect.word_fits`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordConcreteSource.lean). Every corrected carried-source PRINT result derives canonical width from its raw-word decoding; no per-PRINT width premise or whole-heap bound. Full certificate construction, arbitrary older metadata/mixed-order witness equality, raw-field/failure and full machine correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordConcreteSource SectorLisp.WasmBridge.RecordConcrete.PrintEffect.word_fits
  ```

- **decodePrintWord** — [`SectorLisp.WasmBridge.RepairedReader.decodePrintWord`](wasm-interpreter-proof/SectorLispWasm/RepairedPrintWordDecode.lean). Specification definition of the typed raw AX decoder. Unaligned raw cell words/failure behavior are not claimed to round-trip; the pointer theorem supplies exact encoding for admitted original results. Full certificate construction, arbitrary older metadata/mixed-order witness equality, raw-field/failure and full machine correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintWordDecode SectorLisp.WasmBridge.RepairedReader.decodePrintWord
  ```

- **PrintEffect** — [`SectorLisp.WasmBridge.RecordConcrete.PrintEffect`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordConcreteSource.lean). Specification definition. PRINT uses its actual carried names and original recursive source execution, then returns the explicit typed decode of AX rather than an arbitrary encoding alias. Full certificate construction, arbitrary older metadata/mixed-order witness equality, raw-field/failure and full machine correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordConcreteSource SectorLisp.WasmBridge.RecordConcrete.PrintEffect
  ```

### WASM all18 source certificates and actual program

The finite carried-source main entry is `source_program`. It constructs actual READ31 and Eval22 executions; `RecordParsedProgram.Execution.observations` retains their combined observations and fuel/steps. The source is [RecordConcrete.Eval](wasm-interpreter-proof/SectorLispWasm/RepairedRecordConcreteSource.lean); it carries actual ordered name records, refreshes atom fields at READ boundaries and decodes PRINT AX. [SourceCertificateStart and SourceWordCeilingFits](wasm-interpreter-proof/SectorLispWasm/RepairedRecordSourceCertificates.lean) and [RecordParsedProgram.Conditions](wasm-interpreter-proof/SectorLispWasm/RepairedRecordParsedRead.lean) expose the finite source/word/machine/host assumptions. This proves the stated typed finite program, while raw-field/failure behavior and full original-scope correspondence remain open.

- **source program** — [`SectorLisp.WasmBridge.RecordConcrete.source_program`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordSourceProgram.lean). Main finite carried-source program theorem: actual initialized READ31, exact host/cache boundary and full all18 Eval22, with common memory/state, ordered I/O and combined fuel/steps. Read/Eval costs and every recursive certificate are constructed. Finite source execution, root tick budget, final atom/word ceilings and RecordParsedProgram.Conditions (actual input/fuel/memory/host/output capacities) remain explicit. No annotation, cost, certificate, heap-width, post-state or run premise. Raw-field/failure behavior, arbitrary older metadata/mixed-GC witnesses and full original-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordSourceProgram SectorLisp.WasmBridge.RecordConcrete.source_program
  ```

- **record evlis atom widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_evlis_atom_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCallAtomWidth.lean). Derives atom widths throughout finite named Evlis from initial source widths and final atom space. Raw-field/failure behavior, arbitrary older metadata/mixed-GC witnesses and full original-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCallAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_evlis_atom_widths
  ```

- **record evcon atom widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_evcon_atom_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCallAtomWidth.lean). Derives atom widths throughout finite named Evcon from initial source widths and final atom space. Raw-field/failure behavior, arbitrary older metadata/mixed-GC witnesses and full original-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCallAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_evcon_atom_widths
  ```

- **record apply atom widths** — [`SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_apply_atom_widths`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordCallAtomWidth.lean). Derives atom widths throughout finite named Apply from initial source widths and final atom space. Raw-field/failure behavior, arbitrary older metadata/mixed-GC witnesses and full original-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordCallAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.record_apply_atom_widths
  ```

- **parsed source certificate start** — [`SectorLisp.WasmBridge.RecordConcrete.parsed_source_certificate_start`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordSourceCertificates.lean). Actual initialized READ derives the initial source heap, name, field and environment invariants and root width. Raw-field/failure behavior, arbitrary older metadata/mixed-GC witnesses and full original-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordSourceCertificates SectorLisp.WasmBridge.RecordConcrete.parsed_source_certificate_start
  ```

- **eval source certificate exists** — [`SectorLisp.WasmBridge.RecordConcrete.eval_source_certificate_exists`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordSourceCertificates.lean). Every finite all18 carried-source Eval constructs its exact named cost and complete recursive source certificate. Initial source invariants/input width, root tick budget, final atom frontier and WebAssembly32 word ceiling are explicit. No named cost, child certificate, per-node resource, GC certificate or PRINT-width premise. Raw-field/failure behavior, arbitrary older metadata/mixed-GC witnesses and full original-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordSourceCertificates SectorLisp.WasmBridge.RecordConcrete.eval_source_certificate_exists
  ```

- **source eval simulation** — [`SectorLisp.WasmBridge.RecordConcrete.source_eval_simulation`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordSourceCorrectness.lean). Constructs the complete actual Eval22 run and common record state/ordered I/O from finite all18 carried-source Eval. Initial source invariants/input width, root heap/final atom/word bounds, concrete runtime profiles/bindings and actual machine/host input conditions remain explicit. No cost, certificate, child run or future state premise. Raw-field/failure behavior, arbitrary older metadata/mixed-GC witnesses and full original-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordSourceCorrectness SectorLisp.WasmBridge.RecordConcrete.source_eval_simulation
  ```

- **parsed source eval simulation** — [`SectorLisp.WasmBridge.RecordConcrete.parsed_source_eval_simulation`](wasm-interpreter-proof/SectorLispWasm/RepairedRecordSourceCorrectness.lean). Initialized READ supplies source heap/name/field/environment invariants and root width for the full actual Eval22 simulation. Finite root heap/final atom/word bounds, concrete runtime profiles/bindings and actual machine/host input conditions remain explicit. No named cost, source certificate, child run or future state premise. Raw-field/failure behavior, arbitrary older metadata/mixed-GC witnesses and full original-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordSourceCorrectness SectorLisp.WasmBridge.RecordConcrete.parsed_source_eval_simulation
  ```

### WASM abort and failed require execution

The actual require5 failure reaches abort4 through Core machine instructions; the pending host call has no normal resumption. These results complement the finite successful-source main theorem. The current host relation models normal replies, not JavaScript exception objects or the mutated output/event arrays after a limit exception. Interpreter-wide failure triggering and exception observations remain open.

- **browser failure step impossible** — [`SectorLisp.WasmBridge.browser_failure_step_impossible`](wasm-interpreter-proof/SectorLispWasm/HostFailure.lean). At an actual pending host value, the exact browserReply returning none excludes both Core reduction and normal host resumption. This concerns the existing WASM normal-resumption model. Full exception observations, all interpreter guard triggers, raw-field behavior and full original-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFailure SectorLisp.WasmBridge.browser_failure_step_impossible
  ```

- **browser run terminal** — [`SectorLisp.WasmBridge.browser_run_terminal`](wasm-interpreter-proof/SectorLispWasm/HostFailure.lean). A configuration with no BrowserStep has only the empty BrowserRun back to itself. This concerns the existing WASM normal-resumption model. Full exception observations, all interpreter guard triggers, raw-field behavior and full original-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFailure SectorLisp.WasmBridge.browser_run_terminal
  ```

- **browser abort terminal** — [`SectorLisp.WasmBridge.browser_abort_terminal`](wasm-interpreter-proof/SectorLispWasm/HostFailure.lean). Abort import4, with its actual reason/detail and arbitrary real caller context, has no normal continuation. This concerns the existing WASM normal-resumption model. Full exception observations, all interpreter guard triggers, raw-field behavior and full original-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFailure SectorLisp.WasmBridge.browser_abort_terminal
  ```

- **require zero body** — [`SectorLisp.WasmBridge.require_zero_body`](wasm-interpreter-proof/SectorLispWasm/RequireFailure.lean). Executes the actual decoded require body with zero condition through both argument reads and native host dispatch, retaining reason/detail and the pending unreachable continuation. This concerns the existing WASM normal-resumption model. Full exception observations, all interpreter guard triggers, raw-field behavior and full original-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RequireFailure SectorLisp.WasmBridge.require_zero_body
  ```

- **require zero call terminal** — [`SectorLisp.WasmBridge.require_zero_call_terminal`](wasm-interpreter-proof/SectorLispWasm/RequireFailure.lean). Executes the complete actual native require5 call with zero condition to abort4, then proves every continuation is empty and ends in that same configuration. Concrete native/host bindings are explicit; no future run or post-state is a premise. This concerns the existing WASM normal-resumption model. Full exception observations, all interpreter guard triggers, raw-field behavior and full original-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RequireFailure SectorLisp.WasmBridge.require_zero_call_terminal
  ```

### WASM zero-fuel and invalid-pointer execution

`initialized_eval_zero_fuel` derives bindings from the actual current restored store; `eval_zero_fuel_terminal`, `tick_zero_call_terminal` and `decode_invalid_call_terminal` construct complete native calls. These terminal paths retain the complete store, caller and host world. The AbortPath helpers compose actual Core reductions and pending host contexts; concrete entry theorems construct those paths rather than assume future states/runs. These results cover zero fuel and invalid-pointer decoder rejection; other guard triggers and exact failed host observations remain open.

- **initialized eval zero fuel** — [`SectorLisp.WasmBridge.initialized_eval_zero_fuel`](wasm-interpreter-proof/SectorLispWasm/EntryFuelFailure.lean). Current shipped store after actual warm-up/fuel restoration rejects Eval22 at fuel0, for arbitrary raw expression/environment words. Code/import/global/memory bindings are derived; only accepted options with fuel0, actual caller instance and host world are inputs. Full interpreter guard triggering, exact exception observations, raw-field/original-specification correspondence and final full-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.EntryFuelFailure SectorLisp.WasmBridge.initialized_eval_zero_fuel
  ```

- **AbortPath.append** — [`SectorLisp.WasmBridge.AbortPath.append`](wasm-interpreter-proof/SectorLispWasm/AbortCore.lean). Retains an actual Core abort path under an unchanged suspended instruction continuation. Full interpreter guard triggering, exact exception observations, raw-field/original-specification correspondence and final full-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AbortCore SectorLisp.WasmBridge.AbortPath.append
  ```

- **AbortPath.native** — [`SectorLisp.WasmBridge.AbortPath.native`](wasm-interpreter-proof/SectorLispWasm/AbortCore.lean). Retains an actual Core abort path inside the exact native label/local caller context. Full interpreter guard triggering, exact exception observations, raw-field/original-specification correspondence and final full-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AbortCore SectorLisp.WasmBridge.AbortPath.native
  ```

- **call native abort path** — [`SectorLisp.WasmBridge.call_native_abort_path`](wasm-interpreter-proof/SectorLispWasm/AbortCore.lean). Constructs direct call/native invocation around an independently proved body abort path. This is a compositional lemma; concrete entry theorems construct the body path. Full interpreter guard triggering, exact exception observations, raw-field/original-specification correspondence and final full-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AbortCore SectorLisp.WasmBridge.call_native_abort_path
  ```

- **require zero abort path** — [`SectorLisp.WasmBridge.require_zero_abort_path`](wasm-interpreter-proof/SectorLispWasm/AbortCore.lean). Constructs the exact Core require5 path to abort4 from zero condition and concrete bindings, retaining arbitrary reason/detail and store/caller. Full interpreter guard triggering, exact exception observations, raw-field/original-specification correspondence and final full-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AbortCore SectorLisp.WasmBridge.require_zero_abort_path
  ```

- **AbortPath.browser terminal** — [`SectorLisp.WasmBridge.AbortPath.browser_terminal`](wasm-interpreter-proof/SectorLispWasm/AbortCore.lean). Lifts a constructed Core abort path to a real BrowserRun with unchanged store/caller/world and only empty subsequent runs. Full interpreter guard triggering, exact exception observations, raw-field/original-specification correspondence and final full-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AbortCore SectorLisp.WasmBridge.AbortPath.browser_terminal
  ```

- **tick zero body abort** — [`SectorLisp.WasmBridge.tick_zero_body_abort`](wasm-interpreter-proof/SectorLispWasm/TickFailure.lean). Actual zero-fuel tick reaches abort4 with code1/detail0 before fuel-- or steps++; the complete store is retained. Full interpreter guard triggering, exact exception observations, raw-field/original-specification correspondence and final full-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.TickFailure SectorLisp.WasmBridge.tick_zero_body_abort
  ```

- **tick zero call terminal** — [`SectorLisp.WasmBridge.tick_zero_call_terminal`](wasm-interpreter-proof/SectorLispWasm/TickFailure.lean). Constructs the complete native tick6 zero-fuel call and terminal abort4. Concrete global/native/host bindings are inputs; no body execution or failure state is supplied. Full interpreter guard triggering, exact exception observations, raw-field/original-specification correspondence and final full-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.TickFailure SectorLisp.WasmBridge.tick_zero_call_terminal
  ```

- **pointer condition zero** — [`SectorLisp.WasmBridge.pointer_condition_zero`](wasm-interpreter-proof/SectorLispWasm/DecodeFailure.lean). Every raw non-atom pointer with nonzero low alignment bits makes the actual native pointer condition zero. Full interpreter guard triggering, exact exception observations, raw-field/original-specification correspondence and final full-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.DecodeFailure SectorLisp.WasmBridge.pointer_condition_zero
  ```

- **decode invalid body abort** — [`SectorLisp.WasmBridge.decode_invalid_body_abort`](wasm-interpreter-proof/SectorLispWasm/DecodeFailure.lean). Constructs the full native decoder body abort for an invalid raw pointer, with exact code6 and raw pointer detail. Full interpreter guard triggering, exact exception observations, raw-field/original-specification correspondence and final full-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.DecodeFailure SectorLisp.WasmBridge.decode_invalid_body_abort
  ```

- **decode invalid call terminal** — [`SectorLisp.WasmBridge.decode_invalid_call_terminal`](wasm-interpreter-proof/SectorLispWasm/DecodeFailure.lean). Constructs complete actual decoder8 invocation and terminal abort4 for an invalid raw pointer, retaining store/caller/world. Full interpreter guard triggering, exact exception observations, raw-field/original-specification correspondence and final full-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.DecodeFailure SectorLisp.WasmBridge.decode_invalid_call_terminal
  ```

- **ticked native zero fuel** — [`SectorLisp.WasmBridge.ticked_native_zero_fuel`](wasm-interpreter-proof/SectorLispWasm/EntryFuelFailure.lean). Any concretely bound native body beginning with tick6 rejects zero fuel before its remaining body. This is a generic entry theorem; code shape and actual closures/globals remain explicit. Full interpreter guard triggering, exact exception observations, raw-field/original-specification correspondence and final full-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.EntryFuelFailure SectorLisp.WasmBridge.ticked_native_zero_fuel
  ```

- **eval zero fuel terminal** — [`SectorLisp.WasmBridge.eval_zero_fuel_terminal`](wasm-interpreter-proof/SectorLispWasm/EntryFuelFailure.lean). Complete Eval22 rejects zero fuel before any NIL/symbol/application dispatch, for arbitrary raw expression/environment words. Concrete code/import/global bindings are explicit; no source certificate or future execution premise. Full interpreter guard triggering, exact exception observations, raw-field/original-specification correspondence and final full-scope correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.EntryFuelFailure SectorLisp.WasmBridge.eval_zero_fuel_terminal
  ```

## WASM memory-growth failure execution

These entries construct the actual ensure7 growth-failure path, including page rounding, branch selection, memory.grow returning −1, local2 assignment and require5/abort4 with code18 and the original end word. The whole store and host world are retained; temporary native locals are represented in the suspended continuation, and the caller remains unchanged. Every continuation at the abort boundary is empty.

The existing foundation permits memory.grow failure even when successful growth is possible. These are existence proofs for that permitted failure path, not proofs of inevitable failure or deterministic execution. Remaining guard triggers, exact failed JavaScript host observations and full original-specification correspondence remain open.

- **`SectorLisp.WasmBridge.initialized_ensure_growth_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/InitializedEnsureFailure.lean). Derives all native/import/memory bindings from the current restored initialized store; the one-page memory must need growth, and page rounding must not overflow.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InitializedEnsureFailure SectorLisp.WasmBridge.initialized_ensure_growth_failure
  ```

- **`SectorLisp.WasmBridge.ensure_growth_failure_abort`** — [source](wasm-interpreter-proof/SectorLispWasm/EnsureFailure.lean). Concrete memory, native/import bindings and valid local indices are explicit; no future run or failure state is supplied.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.EnsureFailure SectorLisp.WasmBridge.ensure_growth_failure_abort
  ```

- **`SectorLisp.WasmBridge.ensure_body_growth_failure_abort`** — [source](wasm-interpreter-proof/SectorLispWasm/EnsureFailure.lean). Concrete memory, native/import bindings and valid local indices are explicit; no future run or failure state is supplied.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.EnsureFailure SectorLisp.WasmBridge.ensure_body_growth_failure_abort
  ```

- **`SectorLisp.WasmBridge.ensure_call_growth_failure_terminal`** — [source](wasm-interpreter-proof/SectorLispWasm/EnsureFailure.lean). Concrete memory, native/import bindings and valid local indices are explicit; no future run or failure state is supplied.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.EnsureFailure SectorLisp.WasmBridge.ensure_call_growth_failure_terminal
  ```

## WASM failed host observations

The host model now records output/event array appends before their limit exceptions, plus earlier memory writes before a later mutation failure. Ordered mutation success projects to the existing applyHostMutations result; all normal browser replies remain unchanged. The failed execution interface reuses an actual BrowserRun prefix and a real typed pending host boundary; it does not supply a host return value or resume the suspended continuation.

The four concrete call entries below construct Core call/invoke paths and their failure observations. Mutation examples derive the earlier write and subsequent outside-heap or memory-bounds failure from the initial store and explicit bounds, rather than assuming a future mutation outcome. The generic event observation lemmas are compositional and take a separately established ordered mutation result. These results use the existing typed host world and Nat-indexed mutation contract; missing or ill-typed export bindings are unsupported. Full interpreter failure-path integration and original-specification correspondence remain open.

Four finite checks also exercise the unchanged interpreter.js import closures for these exception cases. WebAssembly.Instance is replaced only to expose those actual closures with explicit exports; this is independent runtime evidence, not a formal JavaScript-language proof or a full interpreter run.

- **`SectorLisp.WasmBridge.write_limit_failed_execution`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultExecution.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultExecution SectorLisp.WasmBridge.write_limit_failed_execution
  ```

- **`SectorLisp.WasmBridge.event_mutation_failure_execution`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultExecution.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultExecution SectorLisp.WasmBridge.event_mutation_failure_execution
  ```

- **`SectorLisp.WasmBridge.event_limit_after_write_execution`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultExecution.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultExecution SectorLisp.WasmBridge.event_limit_after_write_execution
  ```

- **`SectorLisp.WasmBridge.event_memory_failure_execution`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultExecution.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultExecution SectorLisp.WasmBridge.event_memory_failure_execution
  ```

- **`SectorLisp.WasmBridge.host_mutation_normal_projection`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultModel.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultModel SectorLisp.WasmBridge.host_mutation_normal_projection
  ```

- **`SectorLisp.WasmBridge.host_mutations_normal_projection`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultModel.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultModel SectorLisp.WasmBridge.host_mutations_normal_projection
  ```

- **`SectorLisp.WasmBridge.browser_outcome_normal_projection`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultModel.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultModel SectorLisp.WasmBridge.browser_outcome_normal_projection
  ```

- **`SectorLisp.WasmBridge.browser_output_limit_observation`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultModel.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultModel SectorLisp.WasmBridge.browser_output_limit_observation
  ```

- **`SectorLisp.WasmBridge.browser_event_limit_observation`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultModel.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultModel SectorLisp.WasmBridge.browser_event_limit_observation
  ```

- **`SectorLisp.WasmBridge.browser_mutation_fault_observation`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultModel.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultModel SectorLisp.WasmBridge.browser_mutation_fault_observation
  ```

- **`SectorLisp.WasmBridge.browser_fault_no_normal_reply`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultExecution.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultExecution SectorLisp.WasmBridge.browser_fault_no_normal_reply
  ```

- **`SectorLisp.WasmBridge.browser_fault_pending_terminal`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultExecution.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultExecution SectorLisp.WasmBridge.browser_fault_pending_terminal
  ```

## WASM allocator capacity failure

These entries construct the complete alloc12 capacity-failure path: one actual tick, saved heap count, unsigned limit comparison, native require5 and terminal abort4 with code2/detail0. Fuel decreases and steps increases exactly once. The heap count, limit and entire memory remain unchanged; neither memory.grow nor new-cell writes execute. Concrete closure/global bindings and nonzero fuel are explicit; no successful allocation, body execution, future failure state or source certificate is supplied.

The initialized main derives those bindings from the current restored shipped module with configured heap_limit0 and positive fuel, and accepts arbitrary raw car/cdr words. A finite check separately executes the same existing alloc12 bytes: a test-only export exposes index12, with all other binary sections byte-identical. It confirms fuel9→8, steps0→1, unchanged whole memory/count/other globals and unchanged output/events. This fixture does not alter the public binary. Other guards, later recursive exhaustion, full failure integration and original-specification correspondence remain open.

- **`SectorLisp.WasmBridge.initialized_alloc_zero_capacity`** — [source](wasm-interpreter-proof/SectorLispWasm/InitializedAllocFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InitializedAllocFailure SectorLisp.WasmBridge.initialized_alloc_zero_capacity
  ```

- **`SectorLisp.WasmBridge.initialized_alloc_capacity_observations`** — [source](wasm-interpreter-proof/SectorLispWasm/InitializedAllocFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InitializedAllocFailure SectorLisp.WasmBridge.initialized_alloc_capacity_observations
  ```

- **`SectorLisp.WasmBridge.alloc_limit_failure_abort`** — [source](wasm-interpreter-proof/SectorLispWasm/AllocFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AllocFailure SectorLisp.WasmBridge.alloc_limit_failure_abort
  ```

- **`SectorLisp.WasmBridge.alloc_body_capacity_abort`** — [source](wasm-interpreter-proof/SectorLispWasm/AllocFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AllocFailure SectorLisp.WasmBridge.alloc_body_capacity_abort
  ```

- **`SectorLisp.WasmBridge.alloc_call_capacity_terminal`** — [source](wasm-interpreter-proof/SectorLispWasm/AllocFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AllocFailure SectorLisp.WasmBridge.alloc_call_capacity_terminal
  ```

- **`SectorLisp.WasmBridge.AllocFailureContext.ticked_observations`** — [source](wasm-interpreter-proof/SectorLispWasm/AllocFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AllocFailure SectorLisp.WasmBridge.AllocFailureContext.ticked_observations
  ```

## WASM atomic address failure

These entries construct the actual atomic address range rejection: p<32768 and p+3≥32768, followed by require5 and terminal abort4 with code5 and the original pointer. The full addr9 call includes its branch/block/native-call contexts; neither field load nor decoder8 executes. The whole store, original caller and host world are unchanged, including fuel/steps. Concrete closure/import bindings are explicit in the general lemmas and derived from the restored shipped module in the initialized main. No future execution, field validity, memory-load result or failure state is supplied.

A separate finite check exposes existing function9 with a test-only export. All nine non-export binary sections are byte-identical. The actual JavaScript host reports the corresponding atomic-field error for pointers32765,32766,32767, with unchanged whole memory, every exported global and output/events. This diagnostic does not modify the public runtime. Remaining guard triggers, later recursive exhaustion, full failure-path integration and raw-field/original-specification correspondence remain open.

- **`SectorLisp.WasmBridge.initialized_addr_atom_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/InitializedAddrFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InitializedAddrFailure SectorLisp.WasmBridge.initialized_addr_atom_failure
  ```

- **`SectorLisp.WasmBridge.addr_atom_guard_failure_abort`** — [source](wasm-interpreter-proof/SectorLispWasm/AddrFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AddrFailure SectorLisp.WasmBridge.addr_atom_guard_failure_abort
  ```

- **`SectorLisp.WasmBridge.addr_atom_body_failure_abort`** — [source](wasm-interpreter-proof/SectorLispWasm/AddrFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AddrFailure SectorLisp.WasmBridge.addr_atom_body_failure_abort
  ```

- **`SectorLisp.WasmBridge.addr_atom_call_failure_terminal`** — [source](wasm-interpreter-proof/SectorLispWasm/AddrFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AddrFailure SectorLisp.WasmBridge.addr_atom_call_failure_terminal
  ```

## WASM accumulated host failure execution

`HostFaultContext` preserves the same failed-import observation through actual saved suffixes, labels, native frames and preceding Core/normal-host execution. Its general rules compose constructed paths; they are not a substitute for constructing a full interpreter run. No failed import is turned into a successful reply or synthetic error return. `browser_fault_pending_terminal` applies at the resulting boundary and rules out every later normal continuation.

`EmitFailure` constructs full native23/24 output-limit and event-limit paths using those rules. An output-limit exception retains the newly appended byte before the event call. An event-limit exception retains the prior byte and appended event. Native24 also retains the selected hit38/39 and suspends its optional LF and caller continuation. `InitializedEmitFailure` derives the bindings from the current restored shipped module. The pre-existing accumulated output/event state and capacities are explicit initial inputs; these entries do not claim that a particular earlier source program necessarily reaches those capacities. Event-limit entries assume no configured mutations; ordered mutation-failure observations remain in the earlier host-failure group and require further whole-interpreter integration.

A separate finite diagnostic exposes existing native23/24 only through added exports, with all nine non-export binary sections byte-identical. Four real WASM/JavaScript cases (CR, each native, each limit) retain exactly the expected output/event lengths and hit38; no LF executes and memory/globals are unchanged. These are finite execution checks, separate from the theorem scope. READ/Eval/Apply/GC and remaining PRINT paths, later recursive exhaustion, other guard triggers and original raw-field/mixed-GC correspondence remain open.

- **`SectorLisp.WasmBridge.initialized_emit_character_output_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/InitializedEmitFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InitializedEmitFailure SectorLisp.WasmBridge.initialized_emit_character_output_failure
  ```

- **`SectorLisp.WasmBridge.initialized_emit_character_event_limit_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/InitializedEmitFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InitializedEmitFailure SectorLisp.WasmBridge.initialized_emit_character_event_limit_failure
  ```

- **`SectorLisp.WasmBridge.emit_byte_output_failure_body`** — [source](wasm-interpreter-proof/SectorLispWasm/EmitFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.EmitFailure SectorLisp.WasmBridge.emit_byte_output_failure_body
  ```

- **`SectorLisp.WasmBridge.emit_byte_event_limit_failure_body`** — [source](wasm-interpreter-proof/SectorLispWasm/EmitFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.EmitFailure SectorLisp.WasmBridge.emit_byte_event_limit_failure_body
  ```

- **`SectorLisp.WasmBridge.emit_byte_output_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/EmitFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.EmitFailure SectorLisp.WasmBridge.emit_byte_output_failure
  ```

- **`SectorLisp.WasmBridge.emit_byte_event_limit_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/EmitFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.EmitFailure SectorLisp.WasmBridge.emit_byte_event_limit_failure
  ```

- **`SectorLisp.WasmBridge.emit_character_output_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/EmitFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.EmitFailure SectorLisp.WasmBridge.emit_character_output_failure
  ```

- **`SectorLisp.WasmBridge.emit_character_event_limit_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/EmitFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.EmitFailure SectorLisp.WasmBridge.emit_character_event_limit_failure
  ```

- **`SectorLisp.WasmBridge.BrowserFaultAt.append`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultContext.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultContext SectorLisp.WasmBridge.BrowserFaultAt.append
  ```

- **`SectorLisp.WasmBridge.BrowserFaultAt.label`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultContext.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultContext SectorLisp.WasmBridge.BrowserFaultAt.label
  ```

- **`SectorLisp.WasmBridge.BrowserFaultAt.native`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultContext.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultContext SectorLisp.WasmBridge.BrowserFaultAt.native
  ```

- **`SectorLisp.WasmBridge.BrowserFailedExecution.before`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultContext.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultContext SectorLisp.WasmBridge.BrowserFailedExecution.before
  ```

- **`SectorLisp.WasmBridge.BrowserFailedExecution.append`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultContext.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultContext SectorLisp.WasmBridge.BrowserFailedExecution.append
  ```

- **`SectorLisp.WasmBridge.BrowserFailedExecution.label`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultContext.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultContext SectorLisp.WasmBridge.BrowserFailedExecution.label
  ```

- **`SectorLisp.WasmBridge.BrowserFailedExecution.native`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultContext.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultContext SectorLisp.WasmBridge.BrowserFailedExecution.native
  ```

- **`SectorLisp.WasmBridge.call_native_failed_execution`** — [source](wasm-interpreter-proof/SectorLispWasm/HostFaultContext.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostFaultContext SectorLisp.WasmBridge.call_native_failed_execution
  ```

## WASM PRINT mutation failure execution

`PrintFailureBridge` constructs the real byte-write/hit prefixes and composes a constructed failed event through complete native23, native24 and put32, preserving their LF/register/caller suffixes. These are composition helpers. `PrintMutationFailure` constructs the concrete full put32→emit24→emit23→event2 path from initial count/memory/capacity/mutation inputs: an earlier admitted write survives a later outside-heap or outside-memory mutation fault, and the byte and selected hit38/39 survive. The failing event is not appended; no LF, packed return value or caller continuation executes. Full put32 output/event-limit failures are also proved. No future run, failure store or child execution is a premise of these concrete entries.

`InitializedPutFailure` derives the native/import bindings from the current restored shipped module for put32 output/event-limit failure. Accumulated initial output/events and no mutations for event-limit cases are explicit. It does not assert that an arbitrary preceding source program reaches those capacities. The general two-mutation theorems cover stores with a live first cell; that is a later heap state, not the empty restored heap.

`HostMutationBounds` proves that both fields of every live cell fit memory when the whole live heap does, excludes a single admitted mutation's outside-memory fault under that invariant, and equates the signed/unsigned count when bounded by an accepted heap limit. This prevents treating the general outside-memory theorem as evidence that this fault is reachable in a coherent heap. `HostMutationsMemorySafety` also derives the single-write global/memory-length frame and excludes outside-memory failure for every ordered mutation list, including skipped events and any number of earlier writes, from the initial full live-heap capacity. Preservation of those invariants through the full interpreter remains open; the signed-count theorem is arithmetic, not a JavaScript-language semantics proof.

A separate finite real-WASM diagnostic exposes existing native12 and32 only through additional exports, leaving all nine non-export sections byte-identical. It first allocates a real cell from initialized fuel9/heap_limit1, then runs put32 with two configured mutations: the first writes42 at65536, the second rejects cell1 outside count1. Byte13/hit38/the first memory write survive; the event and LF are not appended/executed, and globals remain at their post-allocation fuel8/steps1 state. Two other put32 limit cases confirm the corresponding retained observations. No arbitrary heap-count assignment or forged instance is used. These three finite cases are separate evidence from the general Lean theorem scope.

Remaining recursive PRINT/name/list, READ/Eval/Apply/GC failures, other guards, later recursive fuel exhaustion, raw-field/original metadata/mixed-GC correspondence and the final full-scope theorem remain open.

- **`SectorLisp.WasmBridge.initialized_put_output_limit_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/InitializedPutFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InitializedPutFailure SectorLisp.WasmBridge.initialized_put_output_limit_failure
  ```

- **`SectorLisp.WasmBridge.initialized_put_event_limit_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/InitializedPutFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InitializedPutFailure SectorLisp.WasmBridge.initialized_put_event_limit_failure
  ```

- **`SectorLisp.WasmBridge.put_mutation_heap_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/PrintMutationFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.PrintMutationFailure SectorLisp.WasmBridge.put_mutation_heap_failure
  ```

- **`SectorLisp.WasmBridge.put_mutation_memory_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/PrintMutationFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.PrintMutationFailure SectorLisp.WasmBridge.put_mutation_memory_failure
  ```

- **`SectorLisp.WasmBridge.put_output_limit_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/PrintMutationFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.PrintMutationFailure SectorLisp.WasmBridge.put_output_limit_failure
  ```

- **`SectorLisp.WasmBridge.put_event_limit_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/PrintMutationFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.PrintMutationFailure SectorLisp.WasmBridge.put_event_limit_failure
  ```

- **`SectorLisp.WasmBridge.host_live_mutation_room`** — [source](wasm-interpreter-proof/SectorLispWasm/HostMutationBounds.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostMutationBounds SectorLisp.WasmBridge.host_live_mutation_room
  ```

- **`SectorLisp.WasmBridge.host_mutation_memory_fault_impossible`** — [source](wasm-interpreter-proof/SectorLispWasm/HostMutationBounds.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostMutationBounds SectorLisp.WasmBridge.host_mutation_memory_fault_impossible
  ```

- **`SectorLisp.WasmBridge.bounded_heap_count_signed_value`** — [source](wasm-interpreter-proof/SectorLispWasm/HostMutationBounds.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostMutationBounds SectorLisp.WasmBridge.bounded_heap_count_signed_value
  ```

- **`SectorLisp.WasmBridge.emit_byte_event_prefix`** — [source](wasm-interpreter-proof/SectorLispWasm/PrintFailureBridge.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.PrintFailureBridge SectorLisp.WasmBridge.emit_byte_event_prefix
  ```

- **`SectorLisp.WasmBridge.emit_character_byte_prefix`** — [source](wasm-interpreter-proof/SectorLispWasm/PrintFailureBridge.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.PrintFailureBridge SectorLisp.WasmBridge.emit_character_byte_prefix
  ```

- **`SectorLisp.WasmBridge.put_character_prefix`** — [source](wasm-interpreter-proof/SectorLispWasm/PrintFailureBridge.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.PrintFailureBridge SectorLisp.WasmBridge.put_character_prefix
  ```

- **`SectorLisp.WasmBridge.emit_byte_from_event_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/PrintFailureBridge.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.PrintFailureBridge SectorLisp.WasmBridge.emit_byte_from_event_failure
  ```

- **`SectorLisp.WasmBridge.emit_character_from_byte_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/PrintFailureBridge.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.PrintFailureBridge SectorLisp.WasmBridge.emit_character_from_byte_failure
  ```

- **`SectorLisp.WasmBridge.put_from_character_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/PrintFailureBridge.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.PrintFailureBridge SectorLisp.WasmBridge.put_from_character_failure
  ```

- **`SectorLisp.WasmBridge.host_mutation_heap_frame`** — [source](wasm-interpreter-proof/SectorLispWasm/HostMutationsMemorySafety.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostMutationsMemorySafety SectorLisp.WasmBridge.host_mutation_heap_frame
  ```

- **`SectorLisp.WasmBridge.host_mutations_memory_fault_impossible`** — [source](wasm-interpreter-proof/SectorLispWasm/HostMutationsMemorySafety.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.HostMutationsMemorySafety SectorLisp.WasmBridge.host_mutations_memory_fault_impossible
  ```

## WASM recursive name failure execution

`NameFailureContext` lifts actual failed imports and abort paths through the constant-value prefixes left by native33. These are composition helpers. `NameFuelFailure.name_recursive_fuel_failure` constructs complete recursive native33 execution for every finite stored non-NUL name when fuel≤name length: exactly the first fuel name characters are emitted, including each CR/LF expansion, before abort1/0. Earlier store updates, ordered output/events and hit observations survive. The exhausted store is computed from actual tick updates; no child run, recursive certificate or future failure store is a concrete-main premise.

`InitializedNameFuelFailure.initialized_builtin_name_fuel_failure` derives the memory representation and native/import bindings for all twelve actual initialized builtin names, including appended LAMBDA, from the decoded module and proved restored constructor. Initial host output/event capacity and absence of configured mutations are explicit; competing host failures and remaining recursive object/list/READ/Eval/Apply/GC paths are separate obligations. The general name theorem also requires the initial stored name, non-NUL bytes, atomic span and memory capacity.

Thirteen finite real-WASM diagnostic cases expose only existing native33 in the export section; all nine non-export sections stay byte-identical. Original initialized LAMBDA is checked at fuel0…7, including the extra NUL tick required for normal return. A separate explicit pre-call memory fixture A-CR-B is checked at fuel0…4; it is not original builtin data. Prefix bytes/events, CR/LF expansion, hits, fuel/steps and unchanged memory/other globals match in every case. These finite cases are separate evidence from the general Lean theorem.

Complete interpreter success-and-failure correctness and original raw-field/metadata/mixed-GC correspondence remain open.

- **`SectorLisp.WasmBridge.BrowserFaultAt.values`** — [source](wasm-interpreter-proof/SectorLispWasm/NameFailureContext.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.NameFailureContext SectorLisp.WasmBridge.BrowserFaultAt.values
  ```

- **`SectorLisp.WasmBridge.BrowserFailedExecution.values`** — [source](wasm-interpreter-proof/SectorLispWasm/NameFailureContext.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.NameFailureContext SectorLisp.WasmBridge.BrowserFailedExecution.values
  ```

- **`SectorLisp.WasmBridge.AbortPath.failed_execution`** — [source](wasm-interpreter-proof/SectorLispWasm/NameFailureContext.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.NameFailureContext SectorLisp.WasmBridge.AbortPath.failed_execution
  ```

- **`SectorLisp.WasmBridge.print_exhausted_state`** — [source](wasm-interpreter-proof/SectorLispWasm/NameFuelFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.NameFuelFailure SectorLisp.WasmBridge.print_exhausted_state
  ```

- **`SectorLisp.WasmBridge.name_zero_fuel_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/NameFuelFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.NameFuelFailure SectorLisp.WasmBridge.name_zero_fuel_failure
  ```

- **`SectorLisp.WasmBridge.name_recursive_fuel_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/NameFuelFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.NameFuelFailure SectorLisp.WasmBridge.name_recursive_fuel_failure
  ```

- **`SectorLisp.WasmBridge.initialized_builtin_name_fuel_failure`** — [source](wasm-interpreter-proof/SectorLispWasm/InitializedNameFuelFailure.lean).

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InitializedNameFuelFailure SectorLisp.WasmBridge.initialized_builtin_name_fuel_failure
  ```

### Original 8086 readable Eval entry

- **object_zero_fuel_failure** — [`SectorLisp.WasmBridge.object_zero_fuel_failure`](wasm-interpreter-proof/SectorLispWasm/ObjectFuelFailure.lean). Whole object34 fuel-zero failure before branch selection; initial store/caller/world preserved, no pointer restriction.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ObjectFuelFailure SectorLisp.WasmBridge.object_zero_fuel_failure
  ```

- **object_atom_recursive_fuel_failure** — [`SectorLisp.WasmBridge.object_atom_recursive_fuel_failure`](wasm-interpreter-proof/SectorLispWasm/ObjectFuelFailure.lean). Whole object34 reaches recursive name33 fuel exhaustion after its actual tick/hit; initial finite name, memory and host bounds, no child execution premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ObjectFuelFailure SectorLisp.WasmBridge.object_atom_recursive_fuel_failure
  ```

- **initialized_builtin_object_fuel_failure** — [`SectorLisp.WasmBridge.initialized_builtin_object_fuel_failure`](wasm-interpreter-proof/SectorLispWasm/InitializedObjectFuelFailure.lean). Derive full object34 fuel exhaustion for all twelve restored initialized builtin names; exact output prefix and exhausted store.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InitializedObjectFuelFailure SectorLisp.WasmBridge.initialized_builtin_object_fuel_failure
  ```

- **object_atom_fuel_failure** — [`SectorLisp.WasmBridge.object_atom_fuel_failure`](wasm-interpreter-proof/SectorLispWasm/ObjectAtomFuelFailure.lean). Unify fuel-zero and later recursive name failure for the complete object34 atom branch, with their distinct observations.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ObjectAtomFuelFailure SectorLisp.WasmBridge.object_atom_fuel_failure
  ```

- **list_head_atom_fuel_failure** — [`SectorLisp.WasmBridge.list_head_atom_fuel_failure`](wasm-interpreter-proof/SectorLispWasm/ListHeadFuelFailure.lean). Actual list head emits its marker and then executes full object34/name33 fuel failure; previous observations survive the suspended save/tail suffix.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ListHeadFuelFailure SectorLisp.WasmBridge.list_head_atom_fuel_failure
  ```

- **list_native_atom_head_fuel_failure** — [`SectorLisp.WasmBridge.list_native_atom_head_fuel_failure`](wasm-interpreter-proof/SectorLispWasm/ListNativeFuelFailure.lean). Whole list35 tick and actual CAR/CDR reads precede atomic head/name failure; arbitrary tail retained without assuming a child run.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ListNativeFuelFailure SectorLisp.WasmBridge.list_native_atom_head_fuel_failure
  ```

- **object_cell_atom_head_fuel_failure** — [`SectorLisp.WasmBridge.object_cell_atom_head_fuel_failure`](wasm-interpreter-proof/SectorLispWasm/ObjectCellFuelFailure.lean). Whole object34 cell path constructs list35/atomic-head/name33 fuel exhaustion for fuel greater than one, preserving both outer ticks, marker/name observations and suspended callers.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ObjectCellFuelFailure SectorLisp.WasmBridge.object_cell_atom_head_fuel_failure
  ```

- **clean_execution_iff_original_contract** — [`SectorLisp.X86.OriginalInterpreter.clean_execution_iff_original_contract`](SectorLisp/X86/OriginalInterpreterEvalCorrect.lean). Readable original Eval result grouping is equivalent to the complete existing conclusion; no result guarantee is discarded.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.OriginalInterpreterEvalCorrect SectorLisp.X86.OriginalInterpreter.clean_execution_iff_original_contract
  ```

- **original_interpreter_eval_correct** — [`SectorLisp.X86.OriginalInterpreter.original_interpreter_eval_correct`](SectorLisp/X86/OriginalInterpreterEvalCorrect.lean). Readable original Eval entry derives the complete machine/result/state/ordered-I/O guarantee from definitionally unchanged source-resource, entry, valid-data and keyboard/IRET-only PRINT contracts; not an assumption-inhabitability theorem.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.OriginalInterpreterEvalCorrect SectorLisp.X86.OriginalInterpreter.original_interpreter_eval_correct
  ```


### WASM recursive object and list fuel failure

- **object_zero_fuel_failure** — [`SectorLisp.WasmBridge.object_zero_fuel_failure`](wasm-interpreter-proof/SectorLispWasm/ObjectFuelFailure.lean). Whole object34 fuel-zero failure before branch selection; initial store/caller/world preserved, no pointer restriction.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ObjectFuelFailure SectorLisp.WasmBridge.object_zero_fuel_failure
  ```

- **object_atom_recursive_fuel_failure** — [`SectorLisp.WasmBridge.object_atom_recursive_fuel_failure`](wasm-interpreter-proof/SectorLispWasm/ObjectFuelFailure.lean). Whole object34 reaches recursive name33 fuel exhaustion after its actual tick/hit; initial finite name, memory and host bounds, no child execution premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ObjectFuelFailure SectorLisp.WasmBridge.object_atom_recursive_fuel_failure
  ```

- **initialized_builtin_object_fuel_failure** — [`SectorLisp.WasmBridge.initialized_builtin_object_fuel_failure`](wasm-interpreter-proof/SectorLispWasm/InitializedObjectFuelFailure.lean). Derive full object34 fuel exhaustion for all twelve restored initialized builtin names; exact output prefix and exhausted store.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InitializedObjectFuelFailure SectorLisp.WasmBridge.initialized_builtin_object_fuel_failure
  ```

- **object_atom_fuel_failure** — [`SectorLisp.WasmBridge.object_atom_fuel_failure`](wasm-interpreter-proof/SectorLispWasm/ObjectAtomFuelFailure.lean). Unify fuel-zero and later recursive name failure for the complete object34 atom branch, with their distinct observations.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ObjectAtomFuelFailure SectorLisp.WasmBridge.object_atom_fuel_failure
  ```

- **list_head_atom_fuel_failure** — [`SectorLisp.WasmBridge.list_head_atom_fuel_failure`](wasm-interpreter-proof/SectorLispWasm/ListHeadFuelFailure.lean). Actual list head emits its marker and then executes full object34/name33 fuel failure; previous observations survive the suspended save/tail suffix.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ListHeadFuelFailure SectorLisp.WasmBridge.list_head_atom_fuel_failure
  ```

- **list_native_atom_head_fuel_failure** — [`SectorLisp.WasmBridge.list_native_atom_head_fuel_failure`](wasm-interpreter-proof/SectorLispWasm/ListNativeFuelFailure.lean). Whole list35 tick and actual CAR/CDR reads precede atomic head/name failure; arbitrary tail retained without assuming a child run.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ListNativeFuelFailure SectorLisp.WasmBridge.list_native_atom_head_fuel_failure
  ```

- **object_cell_atom_head_fuel_failure** — [`SectorLisp.WasmBridge.object_cell_atom_head_fuel_failure`](wasm-interpreter-proof/SectorLispWasm/ObjectCellFuelFailure.lean). Whole object34 cell path constructs list35/atomic-head/name33 fuel exhaustion for fuel greater than one, preserving both outer ticks, marker/name observations and suspended callers.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ObjectCellFuelFailure SectorLisp.WasmBridge.object_cell_atom_head_fuel_failure
  ```

- **clean_execution_iff_original_contract** — [`SectorLisp.X86.OriginalInterpreter.clean_execution_iff_original_contract`](SectorLisp/X86/OriginalInterpreterEvalCorrect.lean). Readable original Eval result grouping is equivalent to the complete existing conclusion; no result guarantee is discarded.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.OriginalInterpreterEvalCorrect SectorLisp.X86.OriginalInterpreter.clean_execution_iff_original_contract
  ```

- **original_interpreter_eval_correct** — [`SectorLisp.X86.OriginalInterpreter.original_interpreter_eval_correct`](SectorLisp/X86/OriginalInterpreterEvalCorrect.lean). Readable original Eval entry derives the complete machine/result/state/ordered-I/O guarantee from definitionally unchanged source-resource, entry, valid-data and keyboard/IRET-only PRINT contracts; not an assumption-inhabitability theorem.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.OriginalInterpreterEvalCorrect SectorLisp.X86.OriginalInterpreter.original_interpreter_eval_correct
  ```


## WASM carried-source primitive observations

The main `source_program` now derives source input/output traces for both its initialized READ and Eval. The corrected READ retains original parsing; canonical PRINT satisfies the original PRINT relation. Raw-field and full source correspondence remain open.

- **PrintEffect-original** — The decoded PRINT AX pointer satisfies the original concrete PRINT relation with the same state, raw word and events; liveness is derived from PRINT.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordSourceObservations SectorLisp.WasmBridge.RecordConcrete.PrintEffect.original
  ```

- **ReadEffect-original_frame** — The refreshed READ boundary retains original parsing, exact result, heap/cache/name records/frontier/pending and ordered I/O; atom-field equality to the frozen model is not asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordSourceObservations SectorLisp.WasmBridge.RecordConcrete.ReadEffect.original_frame
  ```

- **ReadEffect-source_trace** — Direct carried-state READ source input/output observation law.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordSourceObservations SectorLisp.WasmBridge.RecordConcrete.ReadEffect.source_trace
  ```

- **PrintEffect-source_trace** — Direct canonical PRINT source input/output observation law.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordSourceObservations SectorLisp.WasmBridge.RecordConcrete.PrintEffect.source_trace
  ```

- **eval_source_trace** — Direct all18 carried-source mutual induction derives exact keyboard prefix consumption and appended teletype requests without cost or machine-run premises.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordSourceObservations SectorLisp.WasmBridge.RecordConcrete.eval_source_trace
  ```

- **read_fields_source_trace** — Full field-refreshed READ retains exact original source input/output observations.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordSourceObservations SectorLisp.WasmBridge.RecordConcrete.read_fields_source_trace
  ```

## Original 8086 joint-entry witness

This witness checks all four main premises together for one concrete NIL evaluation with nonempty input; it does not replace the general theorem.

- **joint_hypotheses** — One concrete NIL source/machine entry at IP409/BX2 satisfies all four readable original-main hypotheses jointly with a nonempty keyboard queue. Inhabitability witness, not all-program completeness.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.OriginalInterpreterEntryWitness SectorLisp.X86.OriginalInterpreter.EntryWitness.joint_hypotheses
  ```

- **actual_eval_execution** — Apply the existing general original interpreter main to that jointly admitted concrete NIL entry to construct its full execution/result/state/I/O conclusion.

  ```sh
  lean --run scripts/CheckProof.lean root SectorLisp.X86.OriginalInterpreterEntryWitness SectorLisp.X86.OriginalInterpreter.EntryWitness.actual_eval_execution
  ```


## WASM decoder-admitted raw READ fields

The existing typed decoder now supplies READ memory and actual native field calls for atom-valued and aligned cell-valued fields. The wider map preserves all earlier atom-only pairs. This does not yet integrate the wider view into the complete Eval/GC certificates.

- **decoded_field_word** — The existing typed decoder retains the exact accepted raw i32 word and derives pointer encodability; cell allocation is not inferred.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawFieldView SectorLisp.WasmBridge.RepairedReader.decoded_field_word
  ```

- **field_decoder_domain** — The existing decodePointer domain is exactly native decoder8 acceptance: atom-region or low-two-bits zero.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawFieldView SectorLisp.WasmBridge.RepairedReader.field_decoder_domain
  ```

- **raw_fields_iff** — Decoder-admitted raw atom-region fields retain both typed children and the exact field extent.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawFieldView SectorLisp.WasmBridge.RepairedReader.raw_fields_iff
  ```

- **raw_fields_extends_atoms** — The wider decoded field view retains every earlier atom-only pair with exactly the same children.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawFieldView SectorLisp.WasmBridge.RepairedReader.raw_fields_extends_atoms
  ```

- **raw_fields_stored** — Actual atom-region bytes derive both raw field loads and decoded pointers, including aligned cell-valued fields.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawFieldView SectorLisp.WasmBridge.RepairedReader.raw_fields_stored
  ```

- **ReaderMemory-raw_eval_memory** — Full existing READ memory and heap representation derive evaluator memory with all decoder-admitted raw fields.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawFieldView SectorLisp.WasmBridge.RepairedReader.ReaderMemory.raw_eval_memory
  ```

- **ReaderMemory-raw_field_calls** — Both actual CAR10/CDR11 calls follow from READ final RAM for every admitted raw pair, including cell-valued fields; later dereferences require their own allocation bounds.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawFieldView SectorLisp.WasmBridge.RepairedReader.ReaderMemory.raw_field_calls
  ```

- **raw_read_evaluator_correct** — Every finite original READ constructs its cost and full native31 run, complete state/ordered I/O and wider raw-field memory from initial resource/host contracts. All18 Eval/GC integration remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawFieldView SectorLisp.WasmBridge.RepairedReader.raw_read_evaluator_correct
  ```


## WASM raw-record evaluator continuation

These entries extend the existing repaired interpreter invariant to decoder-admitted raw fields. The new source modules were re-elaborated with pinned Lean4.36.0 and `autoImplicit=false`; their declared entries have only standard Lean axioms. Validation used direct pinned Lean source compilation and declaration audits. The commands below are the existing project entrypoint for reproducing those checks in a prepared pinned Lake environment. The wider state is not yet threaded through all18 source certificates; original raw aliases, mixed-GC outcomes and full success/failure correspondence remain open. No shipped runtime bytes are changed.

- **decoded_word_identity** — Successful existing typed decoding derives encodability and the identical encoded word, with no allocation premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RawWordEncoding SectorLisp.WasmBridge.RepairedReader.decoded_word_identity
  ```

- **decoded_halfword_width** — A decoded unsigned halfword has atom offset below32768 or cell index below8192; cell liveness is independent.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RawWordEncoding SectorLisp.WasmBridge.RepairedReader.decoded_halfword_width
  ```

- **source_half_width** — Actual two-byte source loads are unsigned16-bit words.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawFieldView SectorLisp.WasmBridge.RepairedReader.source_half_width
  ```

- **raw_fields_widths** — All decoder-admitted raw fields satisfy the existing per-field width invariant without a global heap bound or cell liveness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawFieldView SectorLisp.WasmBridge.RepairedReader.raw_fields_widths
  ```

- **RawRecordEvaluationState.native_fields** — The complete raw-record invariant constructs actual CAR10/CDR11 from every successful source fetch.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationState SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.native_fields
  ```

- **RawRecordEvaluationState.field_widths** — The exact raw-record state derives SourceHeap.AtomicFieldWidths from current record bytes.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationState SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.field_widths
  ```

- **raw_read_record_state** — Every finite original READ derives its cost and actual native31 run, returning the complete raw-record evaluator state with the same final RAM and ordered observations. Initial resource and host duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationState SectorLisp.WasmBridge.RepairedReader.raw_read_record_state
  ```

- **RawRecordEvaluationState.alloc_correct** — Actual alloc12 preserves raw fields, ordered records and complete evaluator/name/scanner state; capacities and encodable arguments are explicit entry duties.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationState SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.alloc_correct
  ```

- **RawRecordEvaluationState.afterCollector** — Given an actual collector result, exact store/memory frames and encoded returned children, the complete raw-record state is restored. This is a preservation lemma, not a construction of arbitrary dangling-pointer collection.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationState SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.afterCollector
  ```

- **RawRecordEvaluationState.afterTick** — An actual positive-fuel tick preserves the complete raw-record state.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrimitives SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.afterTick
  ```

- **raw_apply_atom_correct** — Complete actual Apply19 ATOM constructs its machine run and preserves the wider raw-record invariant; source fetches and finite resource duties remain explicit. Returned cell encodability does not imply allocation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrimitives SectorLisp.WasmBridge.RepairedReader.raw_apply_atom_correct
  ```

- **raw_apply_eq_correct** — Complete actual Apply19 EQ constructs its machine run and preserves the wider raw-record invariant; source fetches and finite resource duties remain explicit. Returned cell encodability does not imply allocation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrimitives SectorLisp.WasmBridge.RepairedReader.raw_apply_eq_correct
  ```

- **raw_apply_car_correct** — Complete actual Apply19 CAR constructs its machine run and preserves the wider raw-record invariant; source fetches and finite resource duties remain explicit. Returned cell encodability does not imply allocation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrimitives SectorLisp.WasmBridge.RepairedReader.raw_apply_car_correct
  ```

- **raw_apply_cdr_correct** — Complete actual Apply19 CDR constructs its machine run and preserves the wider raw-record invariant; source fetches and finite resource duties remain explicit. Returned cell encodability does not imply allocation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrimitives SectorLisp.WasmBridge.RepairedReader.raw_apply_cdr_correct
  ```

- **raw_apply_cons_correct** — Complete actual Apply19 CONS constructs its machine run and preserves the wider raw-record invariant; source fetches and finite resource duties remain explicit. Returned cell encodability does not imply allocation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrimitives SectorLisp.WasmBridge.RepairedReader.raw_apply_cons_correct
  ```

- **raw_nil_correct** — Complete actual NIL evaluator entry constructs its machine run and preserves the wider raw-record invariant; source and finite resource duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationBase SectorLisp.WasmBridge.RepairedReader.raw_nil_correct
  ```

- **raw_symbol_correct** — Complete actual SYMBOL evaluator entry constructs its machine run and preserves the wider raw-record invariant; source and finite resource duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationBase SectorLisp.WasmBridge.RepairedReader.raw_symbol_correct
  ```

- **raw_quote_correct** — Complete actual QUOTE evaluator entry constructs its machine run and preserves the wider raw-record invariant; source and finite resource duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationBase SectorLisp.WasmBridge.RepairedReader.raw_quote_correct
  ```

- **raw_read_value_correct** — Full actual native31 resets arbitrary runtime pending exactly once and returns the complete raw-record state at final RAM with original parse result and ordered events. Finite ReadCost, initial state and resource/host duties remain explicit. All18 raw-field integration remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawReadValue SectorLisp.WasmBridge.RepairedReader.raw_read_value_correct
  ```


## WASM raw-record recursive transport

These source modules pass pinned Lean4.36.0 with `autoImplicit=false`, using only standard Lean axioms. The uniform contract retains the existing machine and complete current record state. The Evlis theorem is a compositional induction step; source-only certificate construction and full all18 raw-field simulation remain open.

- **RawRecordEvaluationInputs.afterSilent** — An actual silent prefix transports the full raw-record state and derives child host, input and fuel duties.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationResources SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationInputs.afterSilent
  ```

- **RawRecordEvaluationInputs.tracePrefix** — A parent source trace supplies a smaller child trace and its resource bounds.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationPrefix SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationInputs.tracePrefix
  ```

- **RawRecordEvaluationInputs.afterPrefix** — Exact source keyboard-prefix effects and actual ordered I/O transport the wider raw state and remaining child capacities.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationPrefix SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationInputs.afterPrefix
  ```

- **raw_evaluation_evlis_cons** — Compositional Evlis cons induction step: uniform head/tail child hypotheses, an exact source keyboard trace and an allocation ceiling construct the saved-tail caller, alloc12 and complete raw-record result. The two child simulations and source certificates are not constructed by this lemma.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationEvlis SectorLisp.WasmBridge.RepairedReader.raw_evaluation_evlis_cons
  ```

- **raw_uniform_nil** — The actual nil entry satisfies the full raw-record recursive contract, including source ceilings, fuel/steps, growth, ordered effects and remaining input. Entry source and finite resource duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawUniformBase SectorLisp.WasmBridge.RepairedReader.raw_uniform_nil
  ```

- **raw_uniform_eval_nil** — The actual eval_nil entry satisfies the full raw-record recursive contract, including source ceilings, fuel/steps, growth, ordered effects and remaining input. Entry source and finite resource duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawUniformBase SectorLisp.WasmBridge.RepairedReader.raw_uniform_eval_nil
  ```

- **raw_uniform_evlis_nil** — The actual evlis_nil entry satisfies the full raw-record recursive contract, including source ceilings, fuel/steps, growth, ordered effects and remaining input. Entry source and finite resource duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawUniformBase SectorLisp.WasmBridge.RepairedReader.raw_uniform_evlis_nil
  ```

- **raw_uniform_symbol** — The actual symbol entry satisfies the full raw-record recursive contract, including source ceilings, fuel/steps, growth, ordered effects and remaining input. Entry source and finite resource duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawUniformBase SectorLisp.WasmBridge.RepairedReader.raw_uniform_symbol
  ```

- **raw_uniform_quote** — The actual quote entry satisfies the full raw-record recursive contract, including source ceilings, fuel/steps, growth, ordered effects and remaining input. Entry source and finite resource duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawUniformBase SectorLisp.WasmBridge.RepairedReader.raw_uniform_quote
  ```

- **raw_uniform_apply_atom** — Actual Apply19 ATOM satisfies the same wider recursive contract. Source fetches and finite resource duties remain explicit; no atom-only field premise is introduced.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawUniformPrimitives SectorLisp.WasmBridge.RepairedReader.raw_uniform_apply_atom
  ```

- **raw_uniform_apply_eq** — Actual Apply19 EQ satisfies the same wider recursive contract. Source fetches and finite resource duties remain explicit; no atom-only field premise is introduced.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawUniformPrimitives SectorLisp.WasmBridge.RepairedReader.raw_uniform_apply_eq
  ```

- **raw_uniform_apply_car** — Actual Apply19 CAR satisfies the same wider recursive contract. Source fetches and finite resource duties remain explicit; no atom-only field premise is introduced.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawUniformPrimitives SectorLisp.WasmBridge.RepairedReader.raw_uniform_apply_car
  ```

- **raw_uniform_apply_cdr** — Actual Apply19 CDR satisfies the same wider recursive contract. Source fetches and finite resource duties remain explicit; no atom-only field premise is introduced.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawUniformPrimitives SectorLisp.WasmBridge.RepairedReader.raw_uniform_apply_cdr
  ```

- **raw_uniform_apply_cons** — Actual Apply19 CONS satisfies the same wider recursive contract. Source fetches and finite resource duties remain explicit; no atom-only field premise is introduced.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawUniformPrimitives SectorLisp.WasmBridge.RepairedReader.raw_uniform_apply_cons
  ```


## WASM raw-record Evcon and conditional transport

These pinned Lean4.36.0 modules pass with `autoImplicit=false` and standard Lean axioms. They are compositional source-induction steps over the wider raw-record state. Uniform child hypotheses, source keyboard-prefix facts, successful source fetches and finite resource duties remain explicit. They do not construct all18 source certificates or establish full intended success/failure correspondence.

- **RawRecordEvaluationInputs.afterHit** — An actual hit preserves the wider common recursive input contract.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationHit SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationInputs.afterHit
  ```

- **raw_evaluation_evcon_predicate** — The predicate induction hypothesis and exact source keyboard-prefix transport construct current clause/tail refetch and the full raw-record state after predicate Eval22.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationEvcon SectorLisp.WasmBridge.RepairedReader.raw_evaluation_evcon_predicate
  ```

- **raw_evaluation_evcon_selected** — Uniform predicate/body induction hypotheses construct actual selected Evcon18, current body fetches, hit7, tail Eval22 and caller return with the same raw-record state.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationEvconCases SectorLisp.WasmBridge.RepairedReader.raw_evaluation_evcon_selected
  ```

- **raw_evaluation_evcon_skipped** — Uniform predicate/tail induction hypotheses construct actual skipped Evcon18, current tail refetch, hit8, recursive18 and both return labels.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationEvconCases SectorLisp.WasmBridge.RepairedReader.raw_evaluation_evcon_skipped
  ```

- **raw_evaluation_conditional** — The same uniform Evcon induction hypothesis constructs full conditional Eval22, including tick, static dispatch, native21 dynamic increment, COND18 transfer and caller returns.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationConditional SectorLisp.WasmBridge.RepairedReader.raw_evaluation_conditional
  ```


## WASM raw READ source costs and observations

These entries keep the original finite parser/printer and metadata witnesses explicit while exposing READ final bytes with the decoder-admitted field map. They establish source costs and ordered observations through the existing recursive relations. They do not equate arbitrary older metadata, resolve original PRINT aliases or construct full machine certificates. Pinned Lean4.36.0 validation uses `autoImplicit=false` and standard axioms.

- **refresh_raw_fields_frame** — The decoder-admitted READ boundary preserves the original parser heap, cache, world, ordered records, frontier and pending.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawReadSource SectorLisp.WasmBridge.RepairedReader.refresh_raw_fields_frame
  ```

- **read_raw_fields_of_read** — Every finite original Read gives the explicit raw-field evaluator boundary.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawReadSource SectorLisp.WasmBridge.RepairedReader.read_raw_fields_of_read
  ```

- **read_raw_fields_source** — Recover the original successful parser with identical result/events and all frames; retain the exact raw field equation without identifying older metadata witnesses.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawReadSource SectorLisp.WasmBridge.RepairedReader.read_raw_fields_source
  ```

- **read_raw_fields_cost_erases** — Erase the finite parser cost to the exact raw-field Read boundary.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrimitiveCost SectorLisp.WasmBridge.RepairedReader.read_raw_fields_cost_erases
  ```

- **read_raw_fields_cost_exists** — Derive a finite parser cost from the raw-field Read boundary; no cost is a premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrimitiveCost SectorLisp.WasmBridge.RepairedReader.read_raw_fields_cost_exists
  ```

- **raw_primitive_cost_spec** — The same explicit metadata witnesses and original Read/Print rules establish primitive source-cost soundness and existence with raw READ fields.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrimitiveCost SectorLisp.WasmBridge.RepairedReader.raw_primitive_cost_spec
  ```

- **raw_primitive_source_effects** — The same source metadata and original parser/printer executions establish exact ordered source observations and keyboard prefixes; runtime metadata coherence is separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrimitiveCost SectorLisp.WasmBridge.RepairedReader.raw_primitive_source_effects
  ```

- **raw_eval_cost_exists** — Derive a source-only cost for every finite eval of the explicit raw-READ/original-PRINT effects, across the existing recursive constructors. This is not an actual machine simulation or certificate-existence theorem.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrimitiveCost SectorLisp.WasmBridge.RepairedReader.raw_eval_cost_exists
  ```

- **raw_evlis_cost_exists** — Derive a source-only cost for every finite evlis of the explicit raw-READ/original-PRINT effects, across the existing recursive constructors. This is not an actual machine simulation or certificate-existence theorem.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrimitiveCost SectorLisp.WasmBridge.RepairedReader.raw_evlis_cost_exists
  ```

- **raw_evcon_cost_exists** — Derive a source-only cost for every finite evcon of the explicit raw-READ/original-PRINT effects, across the existing recursive constructors. This is not an actual machine simulation or certificate-existence theorem.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrimitiveCost SectorLisp.WasmBridge.RepairedReader.raw_evcon_cost_exists
  ```

- **raw_apply_cost_exists** — Derive a source-only cost for every finite apply of the explicit raw-READ/original-PRINT effects, across the existing recursive constructors. This is not an actual machine simulation or certificate-existence theorem.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrimitiveCost SectorLisp.WasmBridge.RepairedReader.raw_apply_cost_exists
  ```


## WASM raw-record Apply transport

These pinned Lean4.36.0 source-induction steps use `autoImplicit=false` and standard axioms. They carry the exact wider field map through real lookup/binding calls. Uniform child hypotheses and finite source/resource duties remain explicit; they do not construct full all18 source certificates.

- **raw_evaluation_resolve_simulation** — A uniform recursive Apply induction hypothesis constructs the full symbolic-resolution caller, actual lookup, source result/state, counters and ordered I/O. Finite lookup cost and encodable symbol remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationResolve SectorLisp.WasmBridge.RepairedReader.raw_evaluation_resolve_simulation
  ```

- **raw_evaluation_anonymous_simulation** — A uniform Eval induction hypothesis constructs anonymous Apply, complete Pairlis recursion/allocation, current body fetches, full raw-record state and native caller return. Source binding cost, allocation ceiling and encodable environment remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationAnonymous SectorLisp.WasmBridge.RepairedReader.raw_evaluation_anonymous_simulation
  ```


## WASM raw-record ordinary application and collection

These exact Lean4.36.0 proofs use `autoImplicit=false` and standard axioms. The actual collector is constructed from source car-first collection, source representation, heap ordering and exact peak capacity. This scope does not cover arbitrary mixed collection or dangling-cell dereference, and does not construct all18 recursive source certificates.

- **RawRecordEvaluationInputs.collectorInitial** — Derive the actual collector entry from raw evaluator state and the source frontier.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCollectorInitial SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationInputs.collectorInitial
  ```

- **RawRecordEvaluationState.afterCollectorCopy** — Restore raw evaluator state from an actual car-first copy, preserving ordered names and raw fields; source pointer bounds remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCollectorInitial SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.afterCollectorCopy
  ```

- **raw_collect_source_peak_simulation** — Construct the full native16 run from the same source collection and exact peak budget. Source representation, heap ordering and car-first collection are explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCollectorPeakSimulation SectorLisp.WasmBridge.RepairedReader.raw_collect_source_peak_simulation
  ```

- **raw_evaluation_ordinary_wrapper** — Construct ordinary Eval22 and dynamic21 around a uniform application20 induction hypothesis.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationOrdinary SectorLisp.WasmBridge.RepairedReader.raw_evaluation_ordinary_wrapper
  ```

- **raw_evaluation_application_prefix** — Construct application20 through the two Evlis/Apply child calls to the actual collector entry, using exact source traces.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationApplicationPrefix SectorLisp.WasmBridge.RepairedReader.raw_evaluation_application_prefix
  ```

- **raw_evaluation_application_collected** — Construct full application20 including actual collect16 and caller return. Only two child induction hypotheses remain; car-first source identity, ordering and peak capacity remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationApplicationCollected SectorLisp.WasmBridge.RepairedReader.raw_evaluation_application_collected
  ```

- **raw_evaluation_ordinary_collected** — Compose the proved application20 and collector with ordinary Eval22/dynamic21. Full mutual certificate construction and arbitrary mixed-GC correspondence remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationApplicationCollected SectorLisp.WasmBridge.RepairedReader.raw_evaluation_ordinary_collected
  ```


## WASM raw READ Apply execution

These exact Lean4.36.0 proofs use `autoImplicit=false` and standard axioms. Actual READ/native31 and Apply19 are constructed from the original parser cost and raw boundary, without a child run or future machine state as a premise. The uniform all18 source certificate construction remains open.

- **raw_read_fields_value_correct** — The same finite original parser cost constructs full native31 and returns the explicit refreshed raw-field boundary, preserving original data/cache/names/I/O.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawApplyRead SectorLisp.WasmBridge.RepairedReader.raw_read_fields_value_correct
  ```

- **raw_apply_read_correct** — Construct full READ Apply19: actual tick, dispatch, field fetches, hit16, pending reset, native31 and both caller returns, with the full raw-record state. Source/resource/host capacities remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawApplyRead SectorLisp.WasmBridge.RepairedReader.raw_apply_read_correct
  ```


## WASM raw all18 certified mutual simulation

The raw record state now passes through all18 source constructors in the four actual machine simulations. The source recursors discharge every recursive child hypothesis; runs, caller returns and actual native16 collection are constructed. These exact Lean4.36.0 proofs use `autoImplicit=false` and standard axioms. Their source certificates explicitly carry node resources, symbol/environment encoding, car-first GC compatibility and PRINT result width. Certificate existence from the full intended source, arbitrary older metadata and raw PRINT aliases/mixed-GC correspondence remain open. This is not the final full-scope interpreter theorem.

- **raw_record_named_read_cost_erases** — Erase explicit source annotations or certificates while retaining exact raw READ/original PRINT source states, tick costs, results and ordered events.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceCost SectorLisp.WasmBridge.raw_record_named_read_cost_erases
  ```

- **raw_record_named_print_cost_erases** — Erase explicit source annotations or certificates while retaining exact raw READ/original PRINT source states, tick costs, results and ordered events.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceCost SectorLisp.WasmBridge.raw_record_named_print_cost_erases
  ```

- **raw_record_named_read_cost_extension** — Derive source name-boundary extension from the original parser and unchanged PRINT name boundary.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceCost SectorLisp.WasmBridge.raw_record_named_read_cost_extension
  ```

- **raw_record_named_print_cost_extension** — Derive source name-boundary extension from the original parser and unchanged PRINT name boundary.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceCost SectorLisp.WasmBridge.raw_record_named_print_cost_extension
  ```

- **raw_record_named_eval_cost_erases** — Erase explicit source annotations or certificates while retaining exact raw READ/original PRINT source states, tick costs, results and ordered events.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_eval_cost_erases
  ```

- **raw_record_named_eval_cost_extension** — Derive source name-boundary extension from the original parser and unchanged PRINT name boundary.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_eval_cost_extension
  ```

- **raw_record_named_eval_original** — Recover the exact finite raw READ/original PRINT source derivation by erasure; this does not prove annotation or certificate existence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_eval_original
  ```

- **raw_record_named_eval_preserves_spelling** — Preserve each established source spelling through the named recursive source execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_eval_preserves_spelling
  ```

- **raw_record_named_eval_source_trace** — Derive exact source keyboard-prefix and ordered I/O facts through the raw named source constructors.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_eval_source_trace
  ```

- **raw_record_named_evlis_cost_erases** — Erase explicit source annotations or certificates while retaining exact raw READ/original PRINT source states, tick costs, results and ordered events.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_evlis_cost_erases
  ```

- **raw_record_named_evlis_cost_extension** — Derive source name-boundary extension from the original parser and unchanged PRINT name boundary.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_evlis_cost_extension
  ```

- **raw_record_named_evlis_original** — Recover the exact finite raw READ/original PRINT source derivation by erasure; this does not prove annotation or certificate existence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_evlis_original
  ```

- **raw_record_named_evlis_preserves_spelling** — Preserve each established source spelling through the named recursive source execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_evlis_preserves_spelling
  ```

- **raw_record_named_evlis_source_trace** — Derive exact source keyboard-prefix and ordered I/O facts through the raw named source constructors.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_evlis_source_trace
  ```

- **raw_record_named_evcon_cost_erases** — Erase explicit source annotations or certificates while retaining exact raw READ/original PRINT source states, tick costs, results and ordered events.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_evcon_cost_erases
  ```

- **raw_record_named_evcon_cost_extension** — Derive source name-boundary extension from the original parser and unchanged PRINT name boundary.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_evcon_cost_extension
  ```

- **raw_record_named_evcon_original** — Recover the exact finite raw READ/original PRINT source derivation by erasure; this does not prove annotation or certificate existence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_evcon_original
  ```

- **raw_record_named_evcon_preserves_spelling** — Preserve each established source spelling through the named recursive source execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_evcon_preserves_spelling
  ```

- **raw_record_named_evcon_source_trace** — Derive exact source keyboard-prefix and ordered I/O facts through the raw named source constructors.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_evcon_source_trace
  ```

- **raw_record_named_apply_cost_erases** — Erase explicit source annotations or certificates while retaining exact raw READ/original PRINT source states, tick costs, results and ordered events.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_apply_cost_erases
  ```

- **raw_record_named_apply_cost_extension** — Derive source name-boundary extension from the original parser and unchanged PRINT name boundary.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_apply_cost_extension
  ```

- **raw_record_named_apply_original** — Recover the exact finite raw READ/original PRINT source derivation by erasure; this does not prove annotation or certificate existence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_apply_original
  ```

- **raw_record_named_apply_preserves_spelling** — Preserve each established source spelling through the named recursive source execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_apply_preserves_spelling
  ```

- **raw_record_named_apply_source_trace** — Derive exact source keyboard-prefix and ordered I/O facts through the raw named source constructors.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedSourceProperties SectorLisp.WasmBridge.raw_record_named_apply_source_trace
  ```

- **raw_record_certified_eval_cost_erases** — Erase explicit source annotations or certificates while retaining exact raw READ/original PRINT source states, tick costs, results and ordered events.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCertifiedSourceProperties SectorLisp.WasmBridge.raw_record_certified_eval_cost_erases
  ```

- **raw_record_certified_eval_resources** — Recover the explicitly certified final heap and atom ceilings; this does not derive those certificates from arbitrary source execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCertifiedSourceProperties SectorLisp.WasmBridge.raw_record_certified_eval_resources
  ```

- **raw_record_certified_eval_original** — Recover the exact finite raw READ/original PRINT source derivation by erasure; this does not prove annotation or certificate existence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCertifiedSourceProperties SectorLisp.WasmBridge.raw_record_certified_eval_original
  ```

- **raw_record_certified_evlis_cost_erases** — Erase explicit source annotations or certificates while retaining exact raw READ/original PRINT source states, tick costs, results and ordered events.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCertifiedSourceProperties SectorLisp.WasmBridge.raw_record_certified_evlis_cost_erases
  ```

- **raw_record_certified_evlis_resources** — Recover the explicitly certified final heap and atom ceilings; this does not derive those certificates from arbitrary source execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCertifiedSourceProperties SectorLisp.WasmBridge.raw_record_certified_evlis_resources
  ```

- **raw_record_certified_evlis_original** — Recover the exact finite raw READ/original PRINT source derivation by erasure; this does not prove annotation or certificate existence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCertifiedSourceProperties SectorLisp.WasmBridge.raw_record_certified_evlis_original
  ```

- **raw_record_certified_evcon_cost_erases** — Erase explicit source annotations or certificates while retaining exact raw READ/original PRINT source states, tick costs, results and ordered events.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCertifiedSourceProperties SectorLisp.WasmBridge.raw_record_certified_evcon_cost_erases
  ```

- **raw_record_certified_evcon_resources** — Recover the explicitly certified final heap and atom ceilings; this does not derive those certificates from arbitrary source execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCertifiedSourceProperties SectorLisp.WasmBridge.raw_record_certified_evcon_resources
  ```

- **raw_record_certified_evcon_original** — Recover the exact finite raw READ/original PRINT source derivation by erasure; this does not prove annotation or certificate existence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCertifiedSourceProperties SectorLisp.WasmBridge.raw_record_certified_evcon_original
  ```

- **raw_record_certified_apply_cost_erases** — Erase explicit source annotations or certificates while retaining exact raw READ/original PRINT source states, tick costs, results and ordered events.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCertifiedSourceProperties SectorLisp.WasmBridge.raw_record_certified_apply_cost_erases
  ```

- **raw_record_certified_apply_resources** — Recover the explicitly certified final heap and atom ceilings; this does not derive those certificates from arbitrary source execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCertifiedSourceProperties SectorLisp.WasmBridge.raw_record_certified_apply_resources
  ```

- **raw_record_certified_apply_original** — Recover the exact finite raw READ/original PRINT source derivation by erasure; this does not prove annotation or certificate existence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCertifiedSourceProperties SectorLisp.WasmBridge.raw_record_certified_apply_original
  ```

- **printMemory** — Derive physical PRINT name bytes and bounds from the actual ordered raw-record state.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrint SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.printMemory
  ```

- **raw_apply_print_result_bounded** — Construct full actual PRINT Apply19 with raw-record state and exact ordered output. Only the returned pointer must fit AX; no global 8192-cell heap bound is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrintResult SectorLisp.WasmBridge.RepairedReader.raw_apply_print_result_bounded
  ```

- **raw_record_named_source_print_result_bounded** — Return the uniform raw-record machine/source contract from actual PRINT with current names and explicit returned-pointer width.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrintResult SectorLisp.WasmBridge.RepairedReader.raw_record_named_source_print_result_bounded
  ```

- **raw_record_named_source_read_simulation** — Return the uniform raw-record machine/source contract from original finite raw READ with exact before/after source names and explicit capacities.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNamedPrimitiveSource SectorLisp.WasmBridge.RepairedReader.raw_record_named_source_read_simulation
  ```

- **raw_record_certified_eval_simulation** — Discharge all18 recursive constructors by the four source recursors and construct actual machine execution with the full raw-record state and ordered I/O. Explicit source certificates, car-first GC compatibility and PRINT result width remain premises; full intended certificate existence is open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCertifiedMutualSimulation SectorLisp.WasmBridge.RepairedReader.raw_record_certified_eval_simulation
  ```

- **raw_record_certified_evlis_simulation** — Discharge all18 recursive constructors by the four source recursors and construct actual machine execution with the full raw-record state and ordered I/O. Explicit source certificates, car-first GC compatibility and PRINT result width remain premises; full intended certificate existence is open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCertifiedMutualSimulation SectorLisp.WasmBridge.RepairedReader.raw_record_certified_evlis_simulation
  ```

- **raw_record_certified_evcon_simulation** — Discharge all18 recursive constructors by the four source recursors and construct actual machine execution with the full raw-record state and ordered I/O. Explicit source certificates, car-first GC compatibility and PRINT result width remain premises; full intended certificate existence is open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCertifiedMutualSimulation SectorLisp.WasmBridge.RepairedReader.raw_record_certified_evcon_simulation
  ```

- **raw_record_certified_apply_simulation** — Discharge all18 recursive constructors by the four source recursors and construct actual machine execution with the full raw-record state and ordered I/O. Explicit source certificates, car-first GC compatibility and PRINT result width remain premises; full intended certificate existence is open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCertifiedMutualSimulation SectorLisp.WasmBridge.RepairedReader.raw_record_certified_apply_simulation
  ```


## WASM raw initialized READ and certified program

These exact Lean4.36.0 proofs use `autoImplicit=false` and standard axioms. The actual initialized memory, raw READ31 post-state, host reset and Eval22 execution are derived. The evaluator still requires explicit source certificates and scalar source/host capacities; this does not establish their existence for the full intended original specification. Raw PRINT aliases, arbitrary older metadata/mixed-GC correspondence and full success/failure correctness remain open.

- **RecordEvaluationState.toRaw** — Derive decoder-admitted raw field memory from the same actual initialized heap and ordered name bytes. Only the source field view is refreshed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawStateFromRecord SectorLisp.WasmBridge.RepairedReader.RecordEvaluationState.toRaw
  ```

- **ParseBoundary.raw_record_state** — Preserve the full raw-record state through actual cache/pending resets and the optional host input replacement.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawParseBoundary SectorLisp.WasmBridge.RepairedReader.ParseBoundary.raw_record_state
  ```

- **RawParsedProgram.initialized_read_record** — Construct full exported READ31 from the actual initialized store and one-page memory, returning the raw-record state, source names, result and ordered parsing observations.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawParsedRead SectorLisp.WasmBridge.RepairedReader.RawParsedProgram.initialized_read_record
  ```

- **RawParsedProgram.evaluation_inputs** — Derive evaluator entry duties from the actual raw READ post-state and exact intervening host/cache boundary, with scalar source/host capacities explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawParsedRead SectorLisp.WasmBridge.RepairedReader.RawParsedProgram.evaluation_inputs
  ```

- **RawParsedProgram.certified_program** — Construct both exported READ31 and all18 Eval22 calls from the actual initialized store, through the exact host boundary. Recursive source certificates remain explicit; their full intended existence and raw alias/mixed-GC correspondence remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawParsedProgram SectorLisp.WasmBridge.RepairedReader.RawParsedProgram.certified_program
  ```

- **RawParsedProgram.Execution.observations** — Recover separately the exact parser and evaluator output/events, combined fuel/steps and final full raw-record state.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawParsedProgram SectorLisp.WasmBridge.RepairedReader.RawParsedProgram.Execution.observations
  ```

- **RawParsedProgram.read_fields_program** — Construct the finite READ cost from the original raw READ boundary and compose the initialized program with a subsequent explicitly certified evaluator. No READ cost, machine run or future state is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawParsedProgram SectorLisp.WasmBridge.RepairedReader.RawParsedProgram.read_fields_program
  ```


## WASM raw collection without global heap ordering

These exact Lean4.36.0 proofs use `autoImplicit=false` and standard axioms. The bounded-pointer collector lemmas require finite heap child-pointer bounds instead of global heap ordering. Unreachable forward edges and cycles are admitted. Source car-first identity, a finite representation of the copied root and peak capacity remain explicit; arbitrary dangling fields and mixed-GC correspondence remain open.

- **raw_collect_source_pointer_bounds_simulation** — Construct actual native16 using finite child-pointer bounds and exact source peak capacity. Global heap ordering is unnecessary; unreachable forward edges and cycles are admitted. Root representation and source car-first identity remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationUnorderedCollection SectorLisp.WasmBridge.RepairedReader.raw_collect_source_pointer_bounds_simulation
  ```

- **raw_evaluation_application_pointer_bounds** — Construct complete application20 and actual collect16 from two uniform Evlis/Apply hypotheses using finite heap child-pointer bounds, without global heap ordering.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationUnorderedCollection SectorLisp.WasmBridge.RepairedReader.raw_evaluation_application_pointer_bounds
  ```

- **raw_evaluation_ordinary_pointer_bounds** — Construct ordinary Eval22/dynamic21 and the full application/collector with finite child-pointer bounds. This weaker GC contract is used in all four raw certified mutual simulations.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationUnorderedCollection SectorLisp.WasmBridge.RepairedReader.raw_evaluation_ordinary_pointer_bounds
  ```


## WASM raw finite-copy collector and recursive integration

These exact Lean4.36.0 proofs use `autoImplicit=false` and standard axioms. The raw all18 GC certificate now supplies an exact finite executable source copy and peak capacity, with no whole-heap child liveness, heap ordering or represented tree. Actual native15/native16, compaction, full raw state and recursive caller returns are constructed. Opaque old roots and unvisited dangling fields are admitted. Full intended source-certificate existence, raw PRINT aliases, arbitrary older metadata/mixed-GC correspondence and complete success/failure correctness remain open.

- **raw_copy_source_ticks** — Derive exact tick cost and monotone allocation frontier from finite executable source copy without tree representation or global child-pointer bounds.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCopySourceBounds SectorLisp.WasmBridge.RepairedReader.raw_copy_source_ticks
  ```

- **raw_logical_gc_root_valid** — Bound the result root of finite logical GC from entry encoding and mark order, without whole-heap liveness or tree representation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCopySourceBounds SectorLisp.WasmBridge.RepairedReader.raw_logical_gc_root_valid
  ```

- **raw_copy_source_root_valid** — Derive the executable source result root bound, admitting opaque stopped old pointers.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCopySourceBounds SectorLisp.WasmBridge.RepairedReader.raw_copy_source_root_valid
  ```

- **raw_copy_source_correct** — Construct full native15 directly from finite executable source copy, stored source-cell domains and field encodings. Global child liveness, heap ordering and tree representation are unnecessary.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCopySourceExecution SectorLisp.WasmBridge.RepairedReader.raw_copy_source_correct
  ```

- **raw_collect_body_source_correct** — Construct the full collector body, actual copier children and compaction from finite executable source copy and exact peak/fuel capacities.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCollectorSourceExecution SectorLisp.WasmBridge.RepairedReader.raw_collect_body_source_correct
  ```

- **raw_collect_source_correct** — Construct complete native16 and original caller return from finite executable source copy, without tree representation or global child liveness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCollectorSourceExecution SectorLisp.WasmBridge.RepairedReader.raw_collect_source_correct
  ```

- **raw_logical_gc_encodings** — Preserve all field/root encodings through finite logical collection, including both original recursive orders, without global liveness or tree representation. This is a source encoding lemma, not mixed-order machine correspondence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCollectorEncoding SectorLisp.WasmBridge.RepairedReader.raw_logical_gc_encodings
  ```

- **raw_renumber_encoded** — Preserve arbitrary encodable fields when mark≤base; renumbering never increases a cell index.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCollectorEncoding SectorLisp.WasmBridge.RepairedReader.raw_renumber_encoded
  ```

- **raw_compact_heap_encodings** — Preserve exact old and compacted field encodings without old-region child liveness or global heap ordering.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCollectorEncoding SectorLisp.WasmBridge.RepairedReader.raw_compact_heap_encodings
  ```

- **RawRecordEvaluationState.afterFiniteCollector** — Derive all post-collection encodings and restore full raw evaluator state from the initial actual memory and finite source copy; opaque old roots and unvisited dangling fields are admitted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawFiniteCollectorSimulation SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.afterFiniteCollector
  ```

- **raw_finite_collect_simulation** — Construct actual native16 and its full raw evaluator state directly from finite executable source copy and exact peak/fuel duties. No global child liveness, heap ordering, represented tree or future machine memory is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawFiniteCollectorSimulation SectorLisp.WasmBridge.RepairedReader.raw_finite_collect_simulation
  ```

- **raw_evaluation_application_finite_collected** — Construct complete application20, finite actual GC and original caller return from two uniform Evlis/Apply hypotheses and the exact finite source copy certificate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationFiniteCollection SectorLisp.WasmBridge.RepairedReader.raw_evaluation_application_finite_collected
  ```

- **raw_evaluation_ordinary_finite_collected** — Compose ordinary Eval22/dynamic21 with the finite actual application/GC proof. This contract discharges the application branch in all four raw mutual simulations.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvaluationFiniteCollection SectorLisp.WasmBridge.RepairedReader.raw_evaluation_ordinary_finite_collected
  ```

## WASM raw source budgets and carried-source annotation

These source-only entries derive budgets and costs; the full raw source-certificate existence and intended metadata/PRINT/mixed-GC correspondence remain open. Each entry is checked with pinned Lean4.36.0 and `autoImplicit=false`; only standard Lean axioms are admitted.

- **raw_record_named_read_heap_growth** — Derive monotone source heap frontier and tick-bounded growth through raw READ and all18 Eval rules. No machine run or resource certificate is a premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawHeapGrowth SectorLisp.WasmBridge.raw_record_named_read_heap_growth
  ```

- **raw_record_named_eval_heap_growth** — Derive monotone source heap frontier and tick-bounded growth through raw READ and all18 Eval rules. No machine run or resource certificate is a premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawHeapGrowth SectorLisp.WasmBridge.raw_record_named_eval_heap_growth
  ```

- **raw_record_named_evlis_heap_growth** — Derive raw named Evlis/Evcon/Apply heap growth from their finite source costs, retaining original READ/PRINT and collection.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCallHeapGrowth SectorLisp.WasmBridge.raw_record_named_evlis_heap_growth
  ```

- **raw_record_named_evcon_heap_growth** — Derive raw named Evlis/Evcon/Apply heap growth from their finite source costs, retaining original READ/PRINT and collection.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCallHeapGrowth SectorLisp.WasmBridge.raw_record_named_evcon_heap_growth
  ```

- **raw_record_named_apply_heap_growth** — Derive raw named Evlis/Evcon/Apply heap growth from their finite source costs, retaining original READ/PRINT and collection.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCallHeapGrowth SectorLisp.WasmBridge.raw_record_named_apply_heap_growth
  ```

- **raw_application_source_budgets** — Derive application child budgets, collection peak and final frontier from one parent heap/tick budget and finite source costs.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCallBudgets SectorLisp.WasmBridge.raw_application_source_budgets
  ```

- **raw_record_eval_node_resources** — Derive endpoint and recursive child resources from one source heap/tick budget and final name ceiling, with no future machine state premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNodeResources SectorLisp.WasmBridge.raw_record_eval_node_resources
  ```

- **raw_record_evlis_node_resources** — Derive endpoint and recursive child resources from one source heap/tick budget and final name ceiling, with no future machine state premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNodeResources SectorLisp.WasmBridge.raw_record_evlis_node_resources
  ```

- **raw_record_evcon_node_resources** — Derive endpoint and recursive child resources from one source heap/tick budget and final name ceiling, with no future machine state premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNodeResources SectorLisp.WasmBridge.raw_record_evcon_node_resources
  ```

- **raw_record_apply_node_resources** — Derive endpoint and recursive child resources from one source heap/tick budget and final name ceiling, with no future machine state premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNodeResources SectorLisp.WasmBridge.raw_record_apply_node_resources
  ```

- **raw_evlis_cons_source_resources** — Derive endpoint and recursive child resources from one source heap/tick budget and final name ceiling, with no future machine state premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNodeResources SectorLisp.WasmBridge.raw_evlis_cons_source_resources
  ```

- **raw_evcon_selected_source_resources** — Derive endpoint and recursive child resources from one source heap/tick budget and final name ceiling, with no future machine state premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNodeResources SectorLisp.WasmBridge.raw_evcon_selected_source_resources
  ```

- **raw_evcon_skipped_source_resources** — Derive endpoint and recursive child resources from one source heap/tick budget and final name ceiling, with no future machine state premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNodeResources SectorLisp.WasmBridge.raw_evcon_skipped_source_resources
  ```

- **raw_anonymous_apply_source_resources** — Derive endpoint and recursive child resources from one source heap/tick budget and final name ceiling, with no future machine state premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNodeResources SectorLisp.WasmBridge.raw_anonymous_apply_source_resources
  ```

- **raw_application_child_source_resources** — Derive endpoint and recursive child resources from one source heap/tick budget and final name ceiling, with no future machine state premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawNodeResources SectorLisp.WasmBridge.raw_application_child_source_resources
  ```

- **raw_gc_certificate_from_source_budget** — Construct raw finite-copy GC compatibility and endpoint resources from exact source-copy identity and one call budget; peak capacity is derived. No global child liveness, ordering or represented tree is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcSourceCertificate SectorLisp.WasmBridge.raw_gc_certificate_from_source_budget
  ```

- **raw_application_gc_certificate_from_entry_budget** — Construct raw finite-copy GC compatibility and endpoint resources from exact source-copy identity and one call budget; peak capacity is derived. No global child liveness, ordering or represented tree is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcSourceCertificate SectorLisp.WasmBridge.raw_application_gc_certificate_from_entry_budget
  ```

- **finite_heap_collect_cost_exists** — Finite executable car-first source collection derives its original logical cost; actual decoded PRINT results derive their AX width. Arbitrary original PRINT aliases and mixed-order correspondence remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawConcreteSource SectorLisp.WasmBridge.RawConcrete.finite_heap_collect_cost_exists
  ```

- **PrintEffect.word_fits** — Finite executable car-first source collection derives its original logical cost; actual decoded PRINT results derive their AX width. Arbitrary original PRINT aliases and mixed-order correspondence remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawConcreteSource SectorLisp.WasmBridge.RawConcrete.PrintEffect.word_fits
  ```

- **eval_annotation** — Construct exact raw named costs for all18 carried-source Eval/Evlis/Evcon/Apply rules with raw READ, finite executable car-first GC and actual decoded PRINT. No cost, annotation, resource certificate or machine execution premise. This does not prove arbitrary older metadata, PRINT aliases or full machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawConcreteAnnotation SectorLisp.WasmBridge.RawConcrete.eval_annotation
  ```

- **evlis_annotation** — Construct exact raw named costs for all18 carried-source Eval/Evlis/Evcon/Apply rules with raw READ, finite executable car-first GC and actual decoded PRINT. No cost, annotation, resource certificate or machine execution premise. This does not prove arbitrary older metadata, PRINT aliases or full machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawConcreteAnnotation SectorLisp.WasmBridge.RawConcrete.evlis_annotation
  ```

- **evcon_annotation** — Construct exact raw named costs for all18 carried-source Eval/Evlis/Evcon/Apply rules with raw READ, finite executable car-first GC and actual decoded PRINT. No cost, annotation, resource certificate or machine execution premise. This does not prove arbitrary older metadata, PRINT aliases or full machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawConcreteAnnotation SectorLisp.WasmBridge.RawConcrete.evcon_annotation
  ```

- **apply_annotation** — Construct exact raw named costs for all18 carried-source Eval/Evlis/Evcon/Apply rules with raw READ, finite executable car-first GC and actual decoded PRINT. No cost, annotation, resource certificate or machine execution premise. This does not prove arbitrary older metadata, PRINT aliases or full machine correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawConcreteAnnotation SectorLisp.WasmBridge.RawConcrete.apply_annotation
  ```

## WASM raw source certificates and actual carried-source program

These pinned Lean4.36.0 entries complete certificate construction and actual program execution for the stated finite raw carried source. Initial source widths, scalar budgets/capacities, finite car-first collection and actual decoded PRINT AX remain explicit. Full intended original metadata, PRINT aliases, mixed-GC correspondence and failure integration remain open. `autoImplicit=false` and standard-axiom checks are used.

- **read_raw_fields_atom_widths** — Derive raw READ names, heap/result atom widths and every decoded halfword field width from finite parsing and final atom capacity. Original PRINT preserves widths; no global cell liveness or atom-only fields are assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawSourceAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.read_raw_fields_atom_widths
  ```

- **raw_record_named_read_atom_widths** — Derive raw READ names, heap/result atom widths and every decoded halfword field width from finite parsing and final atom capacity. Original PRINT preserves widths; no global cell liveness or atom-only fields are assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawSourceAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.raw_record_named_read_atom_widths
  ```

- **raw_record_named_print_atom_widths** — Derive raw READ names, heap/result atom widths and every decoded halfword field width from finite parsing and final atom capacity. Original PRINT preserves widths; no global cell liveness or atom-only fields are assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawSourceAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.raw_record_named_print_atom_widths
  ```

- **raw_record_eval_atom_widths** — Preserve names, heap/field/result atom widths through all18 raw named Eval rules, including original mixed-order source GC. This source invariant does not equate mixed-order cell identities.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawEvalAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.raw_record_eval_atom_widths
  ```

- **raw_record_evlis_atom_widths** — Expose all18 raw source width preservation at Evlis/Evcon/Apply entries with initial widths and final atom bound, without a machine run or certificate premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCallAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.raw_record_evlis_atom_widths
  ```

- **raw_record_evcon_atom_widths** — Expose all18 raw source width preservation at Evlis/Evcon/Apply entries with initial widths and final atom bound, without a machine run or certificate premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCallAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.raw_record_evcon_atom_widths
  ```

- **raw_record_apply_atom_widths** — Expose all18 raw source width preservation at Evlis/Evcon/Apply entries with initial widths and final atom bound, without a machine run or certificate premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCallAtomWidth SectorLisp.WasmBridge.RepairedReader.SourceHeap.raw_record_apply_atom_widths
  ```

- **raw_record_named_read_field_coherence** — Derive exact raw field/name-record coherence through raw READ and all18 named Eval rules, retaining original mixed-order source collection and PRINT.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawFieldCoherence SectorLisp.WasmBridge.raw_record_named_read_field_coherence
  ```

- **raw_record_named_eval_field_coherence** — Derive exact raw field/name-record coherence through raw READ and all18 named Eval rules, retaining original mixed-order source collection and PRINT.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawFieldCoherence SectorLisp.WasmBridge.raw_record_named_eval_field_coherence
  ```

- **pairlis_source_result_encoded** — Construct all18 finite raw carried-source named costs and certificates from initial source widths, one root heap/tick budget and final atom/word ceilings. Child certificates, finite-copy GC peak and PRINT width are derived. No global heap liveness, tree representation or machine run is assumed. Arbitrary original metadata, PRINT aliases and mixed-order correspondence remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawSourceCertificates SectorLisp.WasmBridge.RawConcrete.pairlis_source_result_encoded
  ```

- **eval_source_certificate_exists** — Construct all18 finite raw carried-source named costs and certificates from initial source widths, one root heap/tick budget and final atom/word ceilings. Child certificates, finite-copy GC peak and PRINT width are derived. No global heap liveness, tree representation or machine run is assumed. Arbitrary original metadata, PRINT aliases and mixed-order correspondence remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawSourceCertificates SectorLisp.WasmBridge.RawConcrete.eval_source_certificate_exists
  ```

- **source_program** — Construct actual initialized READ31, host reset and full all18 raw Eval22 from finite raw carried-source execution and scalar resource/host capacities. No named cost, recursive certificate or future machine run is a premise. Finite car-first GC and actual decoded PRINT AX remain part of the source; arbitrary original metadata/PRINT aliases/mixed-GC and full failure correspondence remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawSourceProgram SectorLisp.WasmBridge.RawConcrete.source_program
  ```

## WASM mixed-GC boundary and actual collector correspondence

These pinned Lean4.36.0 entries compare arbitrary finite mixed-order source GC with actual native16 at the allocation/frontier/root/visited-shape boundary. Exact recursive heap identity, older metadata, PRINT aliases and full interpreter correspondence remain open. `autoImplicit=false` and standard-axiom checks are used.

- **visit_unique** — Derive a unique finite visited shape, exact allocation count and root identity for arbitrary mixed-order LogicalGc; construct a finite car-first copy from source destination freshness. Old cells are opaque and need no global liveness or represented tree. Heap equality and recursive identity transport are not claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedGcBoundary SectorLisp.WasmBridge.RawGcBoundary.visit_unique
  ```

- **logical_gc_visit** — Derive a unique finite visited shape, exact allocation count and root identity for arbitrary mixed-order LogicalGc; construct a finite car-first copy from source destination freshness. Old cells are opaque and need no global liveness or represented tree. Heap equality and recursive identity transport are not claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedGcBoundary SectorLisp.WasmBridge.RawGcBoundary.logical_gc_visit
  ```

- **logical_gc_frontier_root_unique** — Derive a unique finite visited shape, exact allocation count and root identity for arbitrary mixed-order LogicalGc; construct a finite car-first copy from source destination freshness. Old cells are opaque and need no global liveness or represented tree. Heap equality and recursive identity transport are not claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedGcBoundary SectorLisp.WasmBridge.RawGcBoundary.logical_gc_frontier_root_unique
  ```

- **copy_from_visit** — Derive a unique finite visited shape, exact allocation count and root identity for arbitrary mixed-order LogicalGc; construct a finite car-first copy from source destination freshness. Old cells are opaque and need no global liveness or represented tree. Heap equality and recursive identity transport are not claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedGcBoundary SectorLisp.WasmBridge.RawGcBoundary.copy_from_visit
  ```

- **mixed_gc_has_finite_car_first** — Derive a unique finite visited shape, exact allocation count and root identity for arbitrary mixed-order LogicalGc; construct a finite car-first copy from source destination freshness. Old cells are opaque and need no global liveness or represented tree. Heap equality and recursive identity transport are not claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedGcBoundary SectorLisp.WasmBridge.RawGcBoundary.mixed_gc_has_finite_car_first
  ```

- **heap_collect_has_finite_car_first** — Derive a unique finite visited shape, exact allocation count and root identity for arbitrary mixed-order LogicalGc; construct a finite car-first copy from source destination freshness. Old cells are opaque and need no global liveness or represented tree. Heap equality and recursive identity transport are not claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedGcBoundary SectorLisp.WasmBridge.RawGcBoundary.heap_collect_has_finite_car_first
  ```

- **logical_gc_heap_frame** — Prove exact mixed-GC allocation-region frames/freshness and placement of the uniquely source-determined visited shape in actual result heaps. Old opaque identities are retained; this is not an identity-preserving heap-bijection theorem.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedGcPlacement SectorLisp.WasmBridge.RawGcBoundary.logical_gc_heap_frame
  ```

- **logical_gc_fresh** — Prove exact mixed-GC allocation-region frames/freshness and placement of the uniquely source-determined visited shape in actual result heaps. Old opaque identities are retained; this is not an identity-preserving heap-bijection theorem.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedGcPlacement SectorLisp.WasmBridge.RawGcBoundary.logical_gc_fresh
  ```

- **placed_heap_mono** — Prove exact mixed-GC allocation-region frames/freshness and placement of the uniquely source-determined visited shape in actual result heaps. Old opaque identities are retained; this is not an identity-preserving heap-bijection theorem.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedGcPlacement SectorLisp.WasmBridge.RawGcBoundary.placed_heap_mono
  ```

- **logical_gc_placed** — Prove exact mixed-GC allocation-region frames/freshness and placement of the uniquely source-determined visited shape in actual result heaps. Old opaque identities are retained; this is not an identity-preserving heap-bijection theorem.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedGcPlacement SectorLisp.WasmBridge.RawGcBoundary.logical_gc_placed
  ```

- **logical_gc_same_placed_shape** — Prove exact mixed-GC allocation-region frames/freshness and placement of the uniquely source-determined visited shape in actual result heaps. Old opaque identities are retained; this is not an identity-preserving heap-bijection theorem.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedGcPlacement SectorLisp.WasmBridge.RawGcBoundary.logical_gc_same_placed_shape
  ```

- **placed_compact** — Preserve visited boundary shapes through actual compaction, and prove arbitrary mixed-order HeapCollect results agree on final frontier/root identity. Stored child layouts may differ; full recursive heap correspondence remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedGcCompaction SectorLisp.WasmBridge.RawGcBoundary.placed_compact
  ```

- **heap_collect_frontier_root_unique** — Preserve visited boundary shapes through actual compaction, and prove arbitrary mixed-order HeapCollect results agree on final frontier/root identity. Stored child layouts may differ; full recursive heap correspondence remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedGcCompaction SectorLisp.WasmBridge.RawGcBoundary.heap_collect_frontier_root_unique
  ```

- **heap_collect_same_compacted_shape** — Preserve visited boundary shapes through actual compaction, and prove arbitrary mixed-order HeapCollect results agree on final frontier/root identity. Stored child layouts may differ; full recursive heap correspondence remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedGcCompaction SectorLisp.WasmBridge.RawGcBoundary.heap_collect_same_compacted_shape
  ```

- **raw_mixed_collect_boundary_simulation** — Construct actual native16 from arbitrary finite original mixed-order source GC cost, initial raw state and entry resource budget. Actual execution retains the same root/frontier/ticks and compacted visited boundary shape, full actual raw state and I/O. Source/actual heap identities may differ; heap bijection and recursive evaluator transport remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedCollectorSimulation SectorLisp.WasmBridge.RepairedReader.raw_mixed_collect_boundary_simulation
  ```

## WASM mixed-GC allocation plans and pointer identity

These pinned Lean4.36.0 entries derive actual mixed-GC allocation plans and a bijection between copied node occurrences, then preserve typed identity and primitive results under that permutation. Actual native16 retains the complete raw state/I/O. Full heap-field/fetch, raw atomic-field, metadata, PRINT-alias and recursive interpreter correspondence remain open. `autoImplicit=false` and standard-axiom checks are used.

- **plan_address_bounds** — Construct the exact occurrence-address permutation for arbitrary mixed-GC traversal plans, with bounded canonical/physical indices, both round-trips, explicit inverse, injectivity and surjectivity. Old/uncopied addresses retain identity; heap-field correspondence remains separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAddressPermutation SectorLisp.WasmBridge.RawGcBoundary.plan_address_bounds
  ```

- **plan_index_bounds** — Construct the exact occurrence-address permutation for arbitrary mixed-GC traversal plans, with bounded canonical/physical indices, both round-trips, explicit inverse, injectivity and surjectivity. Old/uncopied addresses retain identity; heap-field correspondence remains separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAddressPermutation SectorLisp.WasmBridge.RawGcBoundary.plan_index_bounds
  ```

- **plan_index_address** — Construct the exact occurrence-address permutation for arbitrary mixed-GC traversal plans, with bounded canonical/physical indices, both round-trips, explicit inverse, injectivity and surjectivity. Old/uncopied addresses retain identity; heap-field correspondence remains separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAddressPermutation SectorLisp.WasmBridge.RawGcBoundary.plan_index_address
  ```

- **plan_address_index** — Construct the exact occurrence-address permutation for arbitrary mixed-GC traversal plans, with bounded canonical/physical indices, both round-trips, explicit inverse, injectivity and surjectivity. Old/uncopied addresses retain identity; heap-field correspondence remains separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAddressPermutation SectorLisp.WasmBridge.RawGcBoundary.plan_address_index
  ```

- **relocate_inverse** — Construct the exact occurrence-address permutation for arbitrary mixed-GC traversal plans, with bounded canonical/physical indices, both round-trips, explicit inverse, injectivity and surjectivity. Old/uncopied addresses retain identity; heap-field correspondence remains separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAddressPermutation SectorLisp.WasmBridge.RawGcBoundary.relocate_inverse
  ```

- **relocate_injective** — Construct the exact occurrence-address permutation for arbitrary mixed-GC traversal plans, with bounded canonical/physical indices, both round-trips, explicit inverse, injectivity and surjectivity. Old/uncopied addresses retain identity; heap-field correspondence remains separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAddressPermutation SectorLisp.WasmBridge.RawGcBoundary.relocate_injective
  ```

- **relocate_surjective** — Construct the exact occurrence-address permutation for arbitrary mixed-GC traversal plans, with bounded canonical/physical indices, both round-trips, explicit inverse, injectivity and surjectivity. Old/uncopied addresses retain identity; heap-field correspondence remains separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAddressPermutation SectorLisp.WasmBridge.RawGcBoundary.relocate_surjective
  ```

- **laid_out_heap_transport** — Construct disjoint contiguous recursive allocation intervals and the actual traversal plan from finite LogicalGc. Equal-valued nodes remain separate occurrences; no global heap liveness or represented tree is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAllocationLayout SectorLisp.WasmBridge.RawGcBoundary.laid_out_heap_transport
  ```

- **logical_gc_allocation_layout** — Construct disjoint contiguous recursive allocation intervals and the actual traversal plan from finite LogicalGc. Equal-valued nodes remain separate occurrences; no global heap liveness or represented tree is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAllocationLayout SectorLisp.WasmBridge.RawGcBoundary.logical_gc_allocation_layout
  ```

- **laid_out_compact** — Preserve exact plans and disjoint node intervals through real compaction; arbitrary original mixed-order HeapCollect results derive plans for the same occurrences and an explicit bijection of new node addresses. Full heap-field/recursive evaluator transport remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcCompactedLayout SectorLisp.WasmBridge.RawGcBoundary.laid_out_compact
  ```

- **heap_collect_allocation_layout** — Preserve exact plans and disjoint node intervals through real compaction; arbitrary original mixed-order HeapCollect results derive plans for the same occurrences and an explicit bijection of new node addresses. Full heap-field/recursive evaluator transport remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcCompactedLayout SectorLisp.WasmBridge.RawGcBoundary.heap_collect_allocation_layout
  ```

- **heap_collect_node_bijection** — Preserve exact plans and disjoint node intervals through real compaction; arbitrary original mixed-order HeapCollect results derive plans for the same occurrences and an explicit bijection of new node addresses. Full heap-field/recursive evaluator transport remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcCompactedLayout SectorLisp.WasmBridge.RawGcBoundary.heap_collect_node_bijection
  ```

- **relocate_outside** — Preserve typed pointer identities, EQ and ATOM results and finite word encodings under the explicit GC occurrence permutation, fixing old/uncopied addresses. Correspondence of fetched heap/atomic operands and recursive evaluator transport remains separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcPointerPermutation SectorLisp.WasmBridge.RawGcBoundary.relocate_outside
  ```

- **relocate_pointer_inverse** — Preserve typed pointer identities, EQ and ATOM results and finite word encodings under the explicit GC occurrence permutation, fixing old/uncopied addresses. Correspondence of fetched heap/atomic operands and recursive evaluator transport remains separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcPointerPermutation SectorLisp.WasmBridge.RawGcBoundary.relocate_pointer_inverse
  ```

- **relocate_pointer_injective** — Preserve typed pointer identities, EQ and ATOM results and finite word encodings under the explicit GC occurrence permutation, fixing old/uncopied addresses. Correspondence of fetched heap/atomic operands and recursive evaluator transport remains separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcPointerPermutation SectorLisp.WasmBridge.RawGcBoundary.relocate_pointer_injective
  ```

- **relocate_eq_result** — Preserve typed pointer identities, EQ and ATOM results and finite word encodings under the explicit GC occurrence permutation, fixing old/uncopied addresses. Correspondence of fetched heap/atomic operands and recursive evaluator transport remains separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcPointerPermutation SectorLisp.WasmBridge.RawGcBoundary.relocate_eq_result
  ```

- **relocate_atom_result** — Preserve typed pointer identities, EQ and ATOM results and finite word encodings under the explicit GC occurrence permutation, fixing old/uncopied addresses. Correspondence of fetched heap/atomic operands and recursive evaluator transport remains separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcPointerPermutation SectorLisp.WasmBridge.RawGcBoundary.relocate_atom_result
  ```

- **relocate_pointer_encoded** — Preserve typed pointer identities, EQ and ATOM results and finite word encodings under the explicit GC occurrence permutation, fixing old/uncopied addresses. Correspondence of fetched heap/atomic operands and recursive evaluator transport remains separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcPointerPermutation SectorLisp.WasmBridge.RawGcBoundary.relocate_pointer_encoded
  ```

- **raw_mixed_collect_layout_simulation** — Construct actual native16 from arbitrary finite original mixed-GC cost and actual raw inputs, retaining full raw state/I/O, root/frontier/ticks, actual source/output allocation plans and the new-node address bijection. Return the actual heap as an admitted original HeapCollect outcome and derive two-sided new-region CAR/CDR correspondence. With explicit source old-prefix closure, derive global heap-field correspondence. Closure at all reachable entries, raw atomic fields and full recursive evaluator correspondence remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedCollectorLayout SectorLisp.WasmBridge.RepairedReader.raw_mixed_collect_layout_simulation
  ```

## WASM mixed-GC heap fields and order observations

- **laid_out_old_bounds** — Define canonical atom/old/node references, derive their bounds from actual allocation layouts, and transport their resolved pointers under the occurrence permutation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcCanonicalFields SectorLisp.WasmBridge.RawGcBoundary.laid_out_old_bounds
  ```

- **root_ref_valid** — Define canonical atom/old/node references, derive their bounds from actual allocation layouts, and transport their resolved pointers under the occurrence permutation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcCanonicalFields SectorLisp.WasmBridge.RawGcBoundary.root_ref_valid
  ```

- **node_fields_refs_valid** — Define canonical atom/old/node references, derive their bounds from actual allocation layouts, and transport their resolved pointers under the occurrence permutation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcCanonicalFields SectorLisp.WasmBridge.RawGcBoundary.node_fields_refs_valid
  ```

- **resolve_ref_relocate** — Define canonical atom/old/node references, derive their bounds from actual allocation layouts, and transport their resolved pointers under the occurrence permutation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcCanonicalFields SectorLisp.WasmBridge.RawGcBoundary.resolve_ref_relocate
  ```

- **root_ref_shift** — Derive actual stored CAR/CDR fields from canonical node references and disjoint allocation plans, without assuming a heap correspondence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcStoredFields SectorLisp.WasmBridge.RawGcBoundary.root_ref_shift
  ```

- **resolve_head_ref** — Derive actual stored CAR/CDR fields from canonical node references and disjoint allocation plans, without assuming a heap correspondence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcStoredFields SectorLisp.WasmBridge.RawGcBoundary.resolve_head_ref
  ```

- **resolve_tail_ref** — Derive actual stored CAR/CDR fields from canonical node references and disjoint allocation plans, without assuming a heap correspondence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcStoredFields SectorLisp.WasmBridge.RawGcBoundary.resolve_tail_ref
  ```

- **laid_out_root_reference** — Derive actual stored CAR/CDR fields from canonical node references and disjoint allocation plans, without assuming a heap correspondence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcStoredFields SectorLisp.WasmBridge.RawGcBoundary.laid_out_root_reference
  ```

- **laid_out_node_fields** — Derive actual stored CAR/CDR fields from canonical node references and disjoint allocation plans, without assuming a heap correspondence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcStoredFields SectorLisp.WasmBridge.RawGcBoundary.laid_out_node_fields
  ```

- **node_fields_total** — Derive two-sided exact CAR/CDR fetch correspondence throughout the new allocation region under the occurrence-address bijection. Old-prefix, raw atomic fields and recursive evaluator correspondence remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcFetchCorrespondence SectorLisp.WasmBridge.RawGcBoundary.node_fields_total
  ```

- **laid_out_new_region_fetch** — Derive two-sided exact CAR/CDR fetch correspondence throughout the new allocation region under the occurrence-address bijection. Old-prefix, raw atomic fields and recursive evaluator correspondence remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcFetchCorrespondence SectorLisp.WasmBridge.RawGcBoundary.laid_out_new_region_fetch
  ```

- **laid_out_new_region_fetch_iff** — Derive two-sided exact CAR/CDR fetch correspondence throughout the new allocation region under the occurrence-address bijection. Old-prefix, raw atomic fields and recursive evaluator correspondence remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcFetchCorrespondence SectorLisp.WasmBridge.RawGcBoundary.laid_out_new_region_fetch_iff
  ```

- **car_first_runs** — Exhibit two permitted original mixed-order collections whose unchanged old field observes different new atoms. This finite non-closed source example diagnoses the old-prefix closure duty; it does not refute initialized reachability or theorems with explicit closure.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcOrderObservation SectorLisp.WasmBridge.RawGcBoundary.OrderObservation.car_first_runs
  ```

- **cdr_first_runs** — Exhibit two permitted original mixed-order collections whose unchanged old field observes different new atoms. This finite non-closed source example diagnoses the old-prefix closure duty; it does not refute initialized reachability or theorems with explicit closure.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcOrderObservation SectorLisp.WasmBridge.RawGcBoundary.OrderObservation.cdr_first_runs
  ```

- **both_collections_run** — Exhibit two permitted original mixed-order collections whose unchanged old field observes different new atoms. This finite non-closed source example diagnoses the old-prefix closure duty; it does not refute initialized reachability or theorems with explicit closure.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcOrderObservation SectorLisp.WasmBridge.RawGcBoundary.OrderObservation.both_collections_run
  ```

- **old_field_observation_differs** — Exhibit two permitted original mixed-order collections whose unchanged old field observes different new atoms. This finite non-closed source example diagnoses the old-prefix closure duty; it does not refute initialized reachability or theorems with explicit closure.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcOrderObservation SectorLisp.WasmBridge.RawGcBoundary.OrderObservation.old_field_observation_differs
  ```

- **source_not_old_closed** — Exhibit two permitted original mixed-order collections whose unchanged old field observes different new atoms. This finite non-closed source example diagnoses the old-prefix closure duty; it does not refute initialized reachability or theorems with explicit closure.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcOrderObservation SectorLisp.WasmBridge.RawGcBoundary.OrderObservation.source_not_old_closed
  ```

## WASM mixed-GC closed-prefix lookup and recursive frames

- **heap_collect_old_agree** — Derive actual old-prefix agreement and compacted freshness from original mixed-GC executions, then a global two-sided heap-field bijection from actual layouts and explicit old-prefix closure. Closure at initialized/recursive entries remains to be discharged.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcHeapCorrespondence SectorLisp.WasmBridge.RawGcBoundary.heap_collect_old_agree
  ```

- **heap_collect_fresh** — Derive actual old-prefix agreement and compacted freshness from original mixed-GC executions, then a global two-sided heap-field bijection from actual layouts and explicit old-prefix closure. Closure at initialized/recursive entries remains to be discharged.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcHeapCorrespondence SectorLisp.WasmBridge.RawGcBoundary.heap_collect_fresh
  ```

- **relocate_old_pointer** — Derive actual old-prefix agreement and compacted freshness from original mixed-GC executions, then a global two-sided heap-field bijection from actual layouts and explicit old-prefix closure. Closure at initialized/recursive entries remains to be discharged.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcHeapCorrespondence SectorLisp.WasmBridge.RawGcBoundary.relocate_old_pointer
  ```

- **laid_out_closed_heap_fetch** — Derive actual old-prefix agreement and compacted freshness from original mixed-GC executions, then a global two-sided heap-field bijection from actual layouts and explicit old-prefix closure. Closure at initialized/recursive entries remains to be discharged.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcHeapCorrespondence SectorLisp.WasmBridge.RawGcBoundary.laid_out_closed_heap_fetch
  ```

- **heap_collect_closed_field_bijection** — Derive actual old-prefix agreement and compacted freshness from original mixed-GC executions, then a global two-sided heap-field bijection from actual layouts and explicit old-prefix closure. Closure at initialized/recursive entries remains to be discharged.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcHeapCorrespondence SectorLisp.WasmBridge.RawGcBoundary.heap_collect_closed_field_bijection
  ```

- **relocated_binding_fetch** — Transport finite association lookup and duplicate-key precedence in both directions across two actual mixed-GC heaps under their occurrence permutation, with explicit source old-prefix closure.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAssocCorrespondence SectorLisp.WasmBridge.RawGcBoundary.relocated_binding_fetch
  ```

- **assoc_relocate** — Transport finite association lookup and duplicate-key precedence in both directions across two actual mixed-GC heaps under their occurrence permutation, with explicit source old-prefix closure.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAssocCorrespondence SectorLisp.WasmBridge.RawGcBoundary.assoc_relocate
  ```

- **heap_collect_closed_assoc_bijection** — Transport finite association lookup and duplicate-key precedence in both directions across two actual mixed-GC heaps under their occurrence permutation, with explicit source old-prefix closure.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAssocCorrespondence SectorLisp.WasmBridge.RawGcBoundary.heap_collect_closed_assoc_bijection
  ```

- **raw_old_agree_trans** — Derive exact entry-prefix heap preservation from finite raw READ and all18 named evaluator rules, retaining both original GC orders and unrestricted stored raw fields. No closure, child-liveness, representation or machine-run premise is used.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawHeapFrame SectorLisp.WasmBridge.raw_old_agree_trans
  ```

- **raw_alloc_old_agree** — Derive exact entry-prefix heap preservation from finite raw READ and all18 named evaluator rules, retaining both original GC orders and unrestricted stored raw fields. No closure, child-liveness, representation or machine-run premise is used.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawHeapFrame SectorLisp.WasmBridge.raw_alloc_old_agree
  ```

- **raw_record_named_read_old_agree** — Derive exact entry-prefix heap preservation from finite raw READ and all18 named evaluator rules, retaining both original GC orders and unrestricted stored raw fields. No closure, child-liveness, representation or machine-run premise is used.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawHeapFrame SectorLisp.WasmBridge.raw_record_named_read_old_agree
  ```

- **raw_record_named_eval_old_agree** — Derive exact entry-prefix heap preservation from finite raw READ and all18 named evaluator rules, retaining both original GC orders and unrestricted stored raw fields. No closure, child-liveness, representation or machine-run premise is used.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawHeapFrame SectorLisp.WasmBridge.raw_record_named_eval_old_agree
  ```

- **raw_read_cost_old_agree** — Derive exact entry-prefix heap preservation from finite raw READ and all18 named evaluator rules, retaining both original GC orders and unrestricted stored raw fields. No closure, child-liveness, representation or machine-run premise is used.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawHeapFrame SectorLisp.WasmBridge.raw_read_cost_old_agree
  ```

- **raw_record_named_evlis_old_agree** — Expose exact prefix frames for raw Evlis/Evcon/Apply from all18 source rules and transport an already established old-prefix closure duty. Prefix agreement alone does not establish closure.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCallHeapFrame SectorLisp.WasmBridge.raw_record_named_evlis_old_agree
  ```

- **raw_record_named_evcon_old_agree** — Expose exact prefix frames for raw Evlis/Evcon/Apply from all18 source rules and transport an already established old-prefix closure duty. Prefix agreement alone does not establish closure.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCallHeapFrame SectorLisp.WasmBridge.raw_record_named_evcon_old_agree
  ```

- **raw_record_named_apply_old_agree** — Expose exact prefix frames for raw Evlis/Evcon/Apply from all18 source rules and transport an already established old-prefix closure duty. Prefix agreement alone does not establish closure.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCallHeapFrame SectorLisp.WasmBridge.raw_record_named_apply_old_agree
  ```

- **raw_old_closed_transport** — Expose exact prefix frames for raw Evlis/Evcon/Apply from all18 source rules and transport an already established old-prefix closure duty. Prefix agreement alone does not establish closure.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawCallHeapFrame SectorLisp.WasmBridge.raw_old_closed_transport
  ```

- **eval_source_old_agree** — Derive exact heap-prefix preservation for actual finite carried-source Eval/Evlis/Evcon/Apply without named-cost, certificate or machine-run premises. Application entry closure, when established, is transported through both recursive calls to the outer collection.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawConcreteHeapFrame SectorLisp.WasmBridge.RawConcrete.eval_source_old_agree
  ```

- **evlis_source_old_agree** — Derive exact heap-prefix preservation for actual finite carried-source Eval/Evlis/Evcon/Apply without named-cost, certificate or machine-run premises. Application entry closure, when established, is transported through both recursive calls to the outer collection.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawConcreteHeapFrame SectorLisp.WasmBridge.RawConcrete.evlis_source_old_agree
  ```

- **evcon_source_old_agree** — Derive exact heap-prefix preservation for actual finite carried-source Eval/Evlis/Evcon/Apply without named-cost, certificate or machine-run premises. Application entry closure, when established, is transported through both recursive calls to the outer collection.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawConcreteHeapFrame SectorLisp.WasmBridge.RawConcrete.evcon_source_old_agree
  ```

- **apply_source_old_agree** — Derive exact heap-prefix preservation for actual finite carried-source Eval/Evlis/Evcon/Apply without named-cost, certificate or machine-run premises. Application entry closure, when established, is transported through both recursive calls to the outer collection.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawConcreteHeapFrame SectorLisp.WasmBridge.RawConcrete.apply_source_old_agree
  ```

- **application_source_collection_closed** — Derive exact heap-prefix preservation for actual finite carried-source Eval/Evlis/Evcon/Apply without named-cost, certificate or machine-run premises. Application entry closure, when established, is transported through both recursive calls to the outer collection.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawConcreteHeapFrame SectorLisp.WasmBridge.RawConcrete.application_source_collection_closed
  ```

## WASM original partial-field source and raw-record lifting

- **fetch** — Transport every defined original partial-field fetch into the actual raw view, and prove finite READ and recursive PRINT parametric in the initial atomic-field view. Heap, pointers, registers, requests and costs are retained.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordFieldLift SectorLisp.WasmBridge.FieldLift.fetch
  ```

- **read_cost** — Transport every defined original partial-field fetch into the actual raw view, and prove finite READ and recursive PRINT parametric in the initial atomic-field view. Heap, pointers, registers, requests and costs are retained.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordFieldLift SectorLisp.WasmBridge.FieldLift.read_cost
  ```

- **print_object_cost** — Transport every defined original partial-field fetch into the actual raw view, and prove finite READ and recursive PRINT parametric in the initial atomic-field view. Heap, pointers, registers, requests and costs are retained.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordFieldLift SectorLisp.WasmBridge.FieldLift.print_object_cost
  ```

- **print_arguments_cost** — Transport every defined original partial-field fetch into the actual raw view, and prove finite READ and recursive PRINT parametric in the initial atomic-field view. Heap, pointers, registers, requests and costs are retained.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordFieldLift SectorLisp.WasmBridge.FieldLift.print_arguments_cost
  ```

- **read** — Lift original corrected READ and PRINT into raw-record primitive semantics, preserving the same metadata family, carried boundaries, literal pointer aliases, costs and events. Metadata stability under atomic-view replacement is explicit; the actual carried family discharges it.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrimitiveLift SectorLisp.WasmBridge.FieldLift.read
  ```

- **print** — Lift original corrected READ and PRINT into raw-record primitive semantics, preserving the same metadata family, carried boundaries, literal pointer aliases, costs and events. Metadata stability under atomic-view replacement is explicit; the actual carried family discharges it.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrimitiveLift SectorLisp.WasmBridge.FieldLift.print
  ```

- **carried_metadata_stable** — Lift original corrected READ and PRINT into raw-record primitive semantics, preserving the same metadata family, carried boundaries, literal pointer aliases, costs and events. Metadata stability under atomic-view replacement is explicit; the actual carried family discharges it.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrimitiveLift SectorLisp.WasmBridge.FieldLift.carried_metadata_stable
  ```

- **eval** — Lift all18 original named Eval/Evlis/Evcon/Apply constructors into raw-record source semantics with exact heap, pointers, costs and events, both original GC orders and arbitrary original PRINT aliases. Require initial partial-field coherence and explicit stability of the unchanged metadata family; no machine run or certificate is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordRecursiveFieldLift SectorLisp.WasmBridge.FieldLift.eval
  ```

- **evlis** — Lift all18 original named Eval/Evlis/Evcon/Apply constructors into raw-record source semantics with exact heap, pointers, costs and events, both original GC orders and arbitrary original PRINT aliases. Require initial partial-field coherence and explicit stability of the unchanged metadata family; no machine run or certificate is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordRecursiveFieldLift SectorLisp.WasmBridge.FieldLift.evlis
  ```

- **evcon** — Lift all18 original named Eval/Evlis/Evcon/Apply constructors into raw-record source semantics with exact heap, pointers, costs and events, both original GC orders and arbitrary original PRINT aliases. Require initial partial-field coherence and explicit stability of the unchanged metadata family; no machine run or certificate is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordRecursiveFieldLift SectorLisp.WasmBridge.FieldLift.evcon
  ```

- **apply** — Lift all18 original named Eval/Evlis/Evcon/Apply constructors into raw-record source semantics with exact heap, pointers, costs and events, both original GC orders and arbitrary original PRINT aliases. Require initial partial-field coherence and explicit stability of the unchanged metadata family; no machine run or certificate is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordRecursiveFieldLift SectorLisp.WasmBridge.FieldLift.apply
  ```

- **read_fields_cost** — Connect actual partial-field READ, host-input reset and all18 named Eval to the raw-record source boundary, retaining exact data/cache/world, records/frontier/pending, pointers, costs and ordered events. Metadata stability stays explicit. Final machine/resource and full successful/failure obligations remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordParsedFieldLift SectorLisp.WasmBridge.FieldLift.read_fields_cost
  ```

- **parsed_eval** — Connect actual partial-field READ, host-input reset and all18 named Eval to the raw-record source boundary, retaining exact data/cache/world, records/frontier/pending, pointers, costs and ordered events. Metadata stability stays explicit. Final machine/resource and full successful/failure obligations remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordParsedFieldLift SectorLisp.WasmBridge.FieldLift.parsed_eval
  ```

## WASM complete Intern28 capacity failure

- **intern_atom_limit_value** — Execute the actual atom-limit comparison for both Boolean values under explicit nonwrapping word bounds.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InternCapacityFailure SectorLisp.WasmBridge.intern_atom_limit_value
  ```

- **intern_capacity_failure** — Execute both actual capacity checks and their conjunction; either rejection constructs pending abort4 reason3/detail0 through native require5.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InternCapacityFailure SectorLisp.WasmBridge.intern_capacity_failure
  ```

- **intern_creation_capacity_terminal** — Execute the real new-name suffix, hit33 and end-local assignments before capacity abort; preserve store/caller and hit world, with copy/frontier updates suspended and no normal resumption.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InternCreationFailure SectorLisp.WasmBridge.intern_creation_capacity_terminal
  ```

- **RepairedIntern.capacity_terminal** — Execute the complete repaired native28 call through both ordered searches and a genuine miss to either capacity abort. Only the length cache changes; retain whole memory, atom frontier, caller and hit33 world, exact pending reason3/detail0 and terminality.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedInternFailure SectorLisp.WasmBridge.RepairedIntern.capacity_terminal
  ```

- **RepairedIntern.original_capacity_terminal** — Specialize the complete native28 capacity failure to the original ordered name records: the fast table introduces no extra source names. Representation, finite token bounds and concrete bindings are explicit; no successful run or future failure certificate is a premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedInternFailure SectorLisp.WasmBridge.RepairedIntern.original_capacity_terminal
  ```

## WASM complete address and field failure calls

- **decode_call_failure** — Reuse the existing invalid decoder-body proof and retain its exact pending abort through actual native decoder8. The original DecodeFailure module and its earlier entries are unchanged.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AddrFailureBindings SectorLisp.WasmBridge.decode_call_failure
  ```

- **addr_atomic_field_failure** — Construct actual atomic load16_u/decoder8 failures, including a bad second field after successful first validation, through the full addr9 body. Also construct the unaligned non-atom body rejection. Preserve exact code6/loaded-word detail, whole store and suspended early-return/cell suffixes; actual memory and finite load bounds are explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AddrFieldFailure SectorLisp.WasmBridge.addr_atomic_field_failure
  ```

- **addr_first_field_body_failure** — Construct actual atomic load16_u/decoder8 failures, including a bad second field after successful first validation, through the full addr9 body. Also construct the unaligned non-atom body rejection. Preserve exact code6/loaded-word detail, whole store and suspended early-return/cell suffixes; actual memory and finite load bounds are explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AddrFieldFailure SectorLisp.WasmBridge.addr_first_field_body_failure
  ```

- **addr_second_field_body_failure** — Construct actual atomic load16_u/decoder8 failures, including a bad second field after successful first validation, through the full addr9 body. Also construct the unaligned non-atom body rejection. Preserve exact code6/loaded-word detail, whole store and suspended early-return/cell suffixes; actual memory and finite load bounds are explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AddrFieldFailure SectorLisp.WasmBridge.addr_second_field_body_failure
  ```

- **addr_unaligned_body_failure** — Construct actual atomic load16_u/decoder8 failures, including a bad second field after successful first validation, through the full addr9 body. Also construct the unaligned non-atom body rejection. Preserve exact code6/loaded-word detail, whole store and suspended early-return/cell suffixes; actual memory and finite load bounds are explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AddrFieldFailure SectorLisp.WasmBridge.addr_unaligned_body_failure
  ```

- **addr_bound_failure** — Execute the successful raw-cell decoder, index assignment and actual unsigned count guard through the complete addr9 body to abort4 code4/index. Retain changed internal local1 and unchanged whole store; no address arithmetic, cell loads or future failure run is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AddrCountFailure SectorLisp.WasmBridge.addr_bound_failure
  ```

- **addr_cell_count_body_failure** — Execute the successful raw-cell decoder, index assignment and actual unsigned count guard through the complete addr9 body to abort4 code4/index. Retain changed internal local1 and unchanged whole store; no address arithmetic, cell loads or future failure run is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.AddrCountFailure SectorLisp.WasmBridge.addr_cell_count_body_failure
  ```

- **field_calls_failure** — Every concrete atom-span, first/second stored-halfword, unaligned input or cell-count trigger propagates through all actual native9/CAR10/CDR11 calls. BrowserRun reaches exact abort4 reason/detail with complete store, caller and host world unchanged and no normal resumption. Source conditions and bindings contain no machine-run/future-failure premise; cell CAR/CDR loads have no separate decoder8 call.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.FieldFailureCalls SectorLisp.WasmBridge.field_calls_failure
  ```

- **field_calls_terminal** — Every concrete atom-span, first/second stored-halfword, unaligned input or cell-count trigger propagates through all actual native9/CAR10/CDR11 calls. BrowserRun reaches exact abort4 reason/detail with complete store, caller and host world unchanged and no normal resumption. Source conditions and bindings contain no machine-run/future-failure premise; cell CAR/CDR loads have no separate decoder8 call.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.FieldFailureCalls SectorLisp.WasmBridge.field_calls_terminal
  ```

- **aligned_raw_cell** — Derive an exact source cell encoding from every raw aligned non-atom i32, without liveness/window assumptions; turn the actual full-domain unsigned count rejection or any invalid finite atomic field pair into the complete native-call failure triggers.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.FieldFailureConditions SectorLisp.WasmBridge.aligned_raw_cell
  ```

- **raw_count_failure_trigger** — Derive an exact source cell encoding from every raw aligned non-atom i32, without liveness/window assumptions; turn the actual full-domain unsigned count rejection or any invalid finite atomic field pair into the complete native-call failure triggers.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.FieldFailureConditions SectorLisp.WasmBridge.raw_count_failure_trigger
  ```

- **atomic_invalid_failure_trigger** — Derive an exact source cell encoding from every raw aligned non-atom i32, without liveness/window assumptions; turn the actual full-domain unsigned count rejection or any invalid finite atomic field pair into the complete native-call failure triggers.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.FieldFailureConditions SectorLisp.WasmBridge.atomic_invalid_failure_trigger
  ```

- **initialized_field_count_failure** — Derive actual address/CAR/CDR/decoder/require/abort bindings from the restored shipped module. Construct all three full initialized calls for every encodable cell when initial count is zero, and every unaligned non-atom input; retain exact abort detail and complete store/caller/world with no normal resumption.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InitializedFieldFailure SectorLisp.WasmBridge.initialized_field_count_failure
  ```

- **initialized_field_unaligned_failure** — Derive actual address/CAR/CDR/decoder/require/abort bindings from the restored shipped module. Construct all three full initialized calls for every encodable cell when initial count is zero, and every unaligned non-atom input; retain exact abort detail and complete store/caller/world with no normal resumption.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.InitializedFieldFailure SectorLisp.WasmBridge.initialized_field_unaligned_failure
  ```

## WASM original PRINT alias words and raw machine execution

- **raw_named_print_word_source** — For every original raw named PRINT alias, retain the exact AX word, metadata, source heap, carried records and ordered events. Derive the decoded result and PRINT branch of the all18 raw certificates, then construct the complete common raw simulation and actual Apply19 BrowserRun returning zero-extended original AX with unchanged memory, exact fuel/steps and full raw fields. Result-fit and global heap-window premises are removed; existing finite runtime/host capacities remain explicit. Typed alias equality, recursive EQ/fetch and full mixed-GC transport are separate duties.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrintWordSimulation SectorLisp.WasmBridge.RepairedReader.raw_named_print_word_source
  ```

- **raw_named_print_word_certificate** — For every original raw named PRINT alias, retain the exact AX word, metadata, source heap, carried records and ordered events. Derive the decoded result and PRINT branch of the all18 raw certificates, then construct the complete common raw simulation and actual Apply19 BrowserRun returning zero-extended original AX with unchanged memory, exact fuel/steps and full raw fields. Result-fit and global heap-window premises are removed; existing finite runtime/host capacities remain explicit. Typed alias equality, recursive EQ/fetch and full mixed-GC transport are separate duties.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrintWordSimulation SectorLisp.WasmBridge.RepairedReader.raw_named_print_word_certificate
  ```

- **raw_named_print_word_simulation** — For every original raw named PRINT alias, retain the exact AX word, metadata, source heap, carried records and ordered events. Derive the decoded result and PRINT branch of the all18 raw certificates, then construct the complete common raw simulation and actual Apply19 BrowserRun returning zero-extended original AX with unchanged memory, exact fuel/steps and full raw fields. Result-fit and global heap-window premises are removed; existing finite runtime/host capacities remain explicit. Typed alias equality, recursive EQ/fetch and full mixed-GC transport are separate duties.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrintWordSimulation SectorLisp.WasmBridge.RepairedReader.raw_named_print_word_simulation
  ```

- **raw_apply_print_alias_word** — For every original raw named PRINT alias, retain the exact AX word, metadata, source heap, carried records and ordered events. Derive the decoded result and PRINT branch of the all18 raw certificates, then construct the complete common raw simulation and actual Apply19 BrowserRun returning zero-extended original AX with unchanged memory, exact fuel/steps and full raw fields. Result-fit and global heap-window premises are removed; existing finite runtime/host capacities remain explicit. Typed alias equality, recursive EQ/fetch and full mixed-GC transport are separate duties.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrintWordSimulation SectorLisp.WasmBridge.RepairedReader.raw_apply_print_alias_word
  ```

- **print_word_simulation** — Connect original partial-field named PRINT with arbitrary result aliases directly to the actual raw machine simulation and all18 PRINT source certificate. Preserve the same metadata family and both boundaries, exact decoded AX, state, costs and events. Initial partial-field coherence and metadata stability are explicit; no future machine run or result-fit premise is supplied. This is the concrete PRINT connection, not completion of all18 recursive alias/mixed-GC transport.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrintWordSimulation SectorLisp.WasmBridge.FieldLift.print_word_simulation
  ```

- **print_word_certificate** — Connect original partial-field named PRINT with arbitrary result aliases directly to the actual raw machine simulation and all18 PRINT source certificate. Preserve the same metadata family and both boundaries, exact decoded AX, state, costs and events. Initial partial-field coherence and metadata stability are explicit; no future machine run or result-fit premise is supplied. This is the concrete PRINT connection, not completion of all18 recursive alias/mixed-GC transport.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRecordPrintWordSimulation SectorLisp.WasmBridge.FieldLift.print_word_certificate
  ```

## WASM PRINT alias identity and native observations

- **print_alias_identity_iff** — For every original PRINT pointer admitted by PtrInHeap, prove that AX decoding preserves its typed identity exactly when PrintResultFits holds. No initialized reachability or recursive simulation is claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasIdentity SectorLisp.WasmBridge.RepairedReader.print_alias_identity_iff
  ```

- **print_alias_eq_probes_iff** — For every original PRINT pointer admitted by PtrInHeap, prove that AX decoding preserves all typed EQ probes exactly when PrintResultFits holds. This identifies the precise identity duty needed by recursive EQ transport.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasIdentity SectorLisp.WasmBridge.RepairedReader.print_alias_eq_probes_iff
  ```

- **print_alias_atom_iff** — Characterize typed ATOM preservation after PRINT AX decoding: admitted atoms retain their tag; an admitted cell retains its tag exactly when its encoded AX is at least 32768. Tag preservation alone does not imply typed identity.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasIdentity SectorLisp.WasmBridge.RepairedReader.print_alias_atom_iff
  ```

- **raw_eq_observes_print_alias** — Construct complete actual EQ Apply19 on two canonical decoded operands with exact tick, raw store and host effects. For a noncanonical original PRINT alias, typed source EQ against that decoded probe returns NIL while the actual call returns truth. Actual operand fetches and the raw runtime contract are explicit; initialized whole-program reachability is not claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasIdentity SectorLisp.WasmBridge.RepairedReader.raw_eq_observes_print_alias
  ```

- **eq_spelling_print_alias_sources** — Construct two genuine finite original PRINT sources for the EQ spelling, with source frontier greater than 9088: atom3584 and cell9088 share AX, source state, four-tick cost and two events, while typed ATOM and EQ distinguish them. Both original source outcomes remain admitted; initialized reachability is not claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasObservation SectorLisp.WasmBridge.RepairedReader.eq_spelling_print_alias_sources
  ```

- **raw_print_eq_spelling_alias_observation** — Under the actual raw runtime, name, memory and finite host/fuel contracts, construct complete Apply19 PRINT returning word3584 with full raw state, unchanged memory and exact ordered effects. The same finite original source execution admits both atom3584 and cell9088. Initialized reachability and full recursive alias correspondence remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasObservation SectorLisp.WasmBridge.RepairedReader.raw_print_eq_spelling_alias_observation
  ```

## WASM mixed-GC heap correspondence and actual EQ

- **raw_eq_after_mixed_gc** — From two genuine original mixed-order GC outcomes, derive both target heap operand fetches through the exact allocation-plan bijection and construct complete actual EQ Apply19. The call preserves the original typed EQ result, exact tick, full raw state, encodability and host effects without requiring equal heap allocation orders or a future run. Arguments and their saved rest are cell pointers; old-prefix closure, positive fuel and the target actual raw runtime state remain explicit. Initialized closure, atomic-field transport and all18 recursive composition remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcEqExecution SectorLisp.WasmBridge.RawGcBoundary.raw_eq_after_mixed_gc
  ```

## WASM mixed-GC atomic fetch and actual collector/EQ continuation

- **atomic_fetch_fixed_iff** — Characterize unchanged atomic-field transport exactly by fixed typed pointers. A decoded field pair is supplied; raw word agreement alone does not establish this identity duty.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAtomicFetch SectorLisp.WasmBridge.RawGcBoundary.atomic_fetch_fixed_iff
  ```

- **heap_collect_closed_fetch_bijection** — Extend two genuine original mixed-order GC outcomes to a two-sided relation for every typed fetch, including atom/NIL arguments and cell-valued raw atomic fields. Exact plans, counts and layouts are derived. Source old-prefix closure and atomic pointers below the mark remain explicit; initialized recursive preservation is not claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAtomicFetch SectorLisp.WasmBridge.RawGcBoundary.heap_collect_closed_fetch_bijection
  ```

- **read_heap_closed** — Derive every old-prefix closure of the heap returned by original finite READ from input heap validity and the actual reader derivation. No atomic-field liveness or machine/resource premise is required. Connecting input validity to actual initialization remains separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcClosure SectorLisp.WasmBridge.RawGcBoundary.read_heap_closed
  ```

- **resolved_ref_old** — Resolve every valid canonical node/old/atom reference below the compacted frontier. The actual allocation plan supplies new-node bounds; old nodes remain opaque.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcClosure SectorLisp.WasmBridge.RawGcBoundary.resolved_ref_old
  ```

- **laid_out_closed** — Derive closure of the entire compacted heap from its actual layout, old-prefix agreement and source prefix closure. New child bounds follow from canonical node fields rather than being supplied as output invariants.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcClosure SectorLisp.WasmBridge.RawGcBoundary.laid_out_closed
  ```

- **heap_collect_closed** — Every genuine original mixed-order GC outcome establishes closure at its own returned frontier from source old-prefix closure and mark/frontier order. No global source liveness, heap ordering or represented tree is assumed. Recursive preservation before the next collection remains separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcClosure SectorLisp.WasmBridge.RawGcBoundary.heap_collect_closed
  ```

- **raw_eq_after_mixed_gc_atomic** — Construct complete actual EQ Apply19 after two genuine original mixed-order GC outcomes, with arbitrary typed argument/rest pointers. Both target operand fetches are derived from the heap/atomic relation. Preserve the original typed EQ result, exact tick, full raw state, encodability and host effects. Source old-prefix closure, old atomic pointers and the target runtime remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAtomicEqExecution SectorLisp.WasmBridge.RawGcBoundary.raw_eq_after_mixed_gc_atomic
  ```

- **raw_collect_then_eq** — Construct complete actual native16 from entry raw-state/resource inputs and finite executable source copy, then complete actual EQ in that exact returned store, memory, caller and host world. Also construct one concatenated native16/drop/EQ instruction execution with the same final state and observations. Compare with any original mixed-order GC outcome and derive the target operand fetches, returned closure, exact ticks and combined host effects. Neither a post-GC runtime nor a future machine run is a premise. Atomic old pointers, source prefix closure, finite copy/peak capacity and actual collector binding remain explicit. This instruction sequence does not complete the all18 recursive or full-program correspondence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcThenEq SectorLisp.WasmBridge.RawGcBoundary.raw_collect_then_eq
  ```

## WASM all18 raw source heap frames and collection closure

- **raw_eval_keeps** — Derive exact entry-prefix heap agreement and frontier monotonicity through every original raw named Eval rule. All18 source recursors retain both mixed GC orders, original PRINT aliases, records and metadata predicates. No heap validity, child liveness, metadata stability, child frame or machine run is assumed. Source annotation existence and full machine correspondence remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawSourceHeapFrame SectorLisp.WasmBridge.RawGcBoundary.raw_eval_keeps
  ```

- **raw_evlis_keeps** — Derive exact entry-prefix heap agreement and frontier monotonicity through every original raw named Evlis rule. All18 source recursors retain both mixed GC orders, original PRINT aliases, records and metadata predicates. No heap validity, child liveness, metadata stability, child frame or machine run is assumed. Source annotation existence and full machine correspondence remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawSourceHeapFrame SectorLisp.WasmBridge.RawGcBoundary.raw_evlis_keeps
  ```

- **raw_evcon_keeps** — Derive exact entry-prefix heap agreement and frontier monotonicity through every original raw named Evcon rule. All18 source recursors retain both mixed GC orders, original PRINT aliases, records and metadata predicates. No heap validity, child liveness, metadata stability, child frame or machine run is assumed. Source annotation existence and full machine correspondence remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawSourceHeapFrame SectorLisp.WasmBridge.RawGcBoundary.raw_evcon_keeps
  ```

- **raw_apply_keeps** — Derive exact entry-prefix heap agreement and frontier monotonicity through every original raw named Apply rule. All18 source recursors retain both mixed GC orders, original PRINT aliases, records and metadata predicates. No heap validity, child liveness, metadata stability, child frame or machine run is assumed. Source annotation existence and full machine correspondence remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawSourceHeapFrame SectorLisp.WasmBridge.RawGcBoundary.raw_apply_keeps
  ```

- **raw_application_gc_closed** — Derive GC-input old-prefix closure from the two actual all18 raw named Evlis/Apply source children and the parent entry closure, then derive closure of either original mixed-order GC outcome and exact agreement with the parent old heap. No child frame, global heap ordering/liveness, atomic-field duty or output closure is assumed. Parent entry closure remains explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawSourceHeapFrame SectorLisp.WasmBridge.RawGcBoundary.raw_application_gc_closed
  ```

- **raw_read_application_gc_closed** — Derive both application collection closures and exact old-heap agreement directly from original finite READ, its input heap validity and the actual all18 raw named Evlis/Apply source children. Only the evaluator entry heap is matched to the parsed heap, permitting field refresh and host-input reset. No parent closure, child frame, metadata stability, source certificate or future machine state is assumed. Actual initialization, annotation existence and full machine correspondence remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawSourceHeapFrame SectorLisp.WasmBridge.RawGcBoundary.raw_read_application_gc_closed
  ```

## WASM original READ and all18 application collector/EQ bridge

- **raw_read_application_collect_then_eq** — Construct actual native16/drop/EQ from original finite READ, its input heap validity and all18 raw named Evlis/Apply children, collecting the actual Apply result at the parent entry frontier. Derive collector order and source prefix closure from READ and the source recursors, rather than assuming either condition or child heap frames. The GC-entry raw runtime uses the same source children final names. Retain any original mixed-order comparison outcome and derive the complete concatenated execution, returned raw state/heap closure, ticks, memory growth and host effects. Atomic old decoded pointers, finite copy/peak resources and actual binding remain explicit. This does not construct the children machine runs, initialized atomic invariants, original annotation witnesses or the full program/host theorem.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawReadApplicationGcThenEq SectorLisp.WasmBridge.RawGcBoundary.raw_read_application_collect_then_eq
  ```

## WASM selected-field and allocating mixed-GC continuation

- **atomic_fields_old_selected** — Derive the selected atomic-pair duty from the earlier global AtomicFieldsOld duty and an actual source fetch; a cell argument needs no atomic condition. This implication does not establish initialization.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAtomicFetch SectorLisp.WasmBridge.RawGcBoundary.atomic_fields_old_selected
  ```

- **relocate_selected_fetch** — Derive a target typed fetch from the actual shared two-sided heap relation and its source fetch. Only an atomic argument requires old decoded pointers in that selected pair; unused raw fields and cell arguments impose no atomic duty. No target fetch is a premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAtomicFetch SectorLisp.WasmBridge.RawGcBoundary.relocate_selected_fetch
  ```

- **raw_eq_after_mixed_gc_selected** — Construct complete actual EQ after either original mixed-GC outcome with only the two selected atomic pairs outside the actual compacted interval. Old pointers and dangling cells at or beyond the returned frontier are retained; cell operands impose no atomic condition. Preserve the original typed EQ result, ticks, complete raw state and host effects. Source prefix closure and target raw runtime remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAtomicEqExecution SectorLisp.WasmBridge.RawGcBoundary.raw_eq_after_mixed_gc_selected
  ```

- **raw_collect_then_eq_selected** — Construct complete actual native16/drop/EQ from GC-entry runtime and finite source copy, preserving either original mixed-order comparison outcome. Only its two selected atomic pairs must lie outside the actual compacted interval, including dangling cells above the returned frontier. Unused fields impose no condition. Derive target fetches, returned raw state/closure, ticks, growth and host effects. Prefix closure, GC-entry runtime/resources/binding remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcThenEq SectorLisp.WasmBridge.RawGcBoundary.raw_collect_then_eq_selected
  ```

- **raw_read_application_collect_then_eq_selected** — Original finite READ and all18 raw named Evlis/Apply children discharge parent-frontier order and source prefix closure, then construct actual native16/drop/EQ with only the two selected atomic pairs outside the actual compacted interval. Collect the actual Apply result at the parent frontier and retain the same final source names and either mixed-GC outcome. Dangling outside cells are retained; no global atomic condition, child heap frame or future machine run is supplied. GC-entry runtime/resources/binding and the selected interval duty remain explicit; children machine execution, initialization and full host correspondence remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawReadApplicationGcThenEq SectorLisp.WasmBridge.RawGcBoundary.raw_read_application_collect_then_eq_selected
  ```

- **raw_projection_after_mixed_gc_selected** — Construct complete actual CAR or CDR after either original mixed-GC outcome. Derive both target operand fetches from the shared heap relation and require outside-interval pointers only in selected atomic pairs, retaining dangling cells above the returned frontier. Return the corresponding typed pointer, exact tick, full raw state and host effects without an allocated-result premise. Source prefix closure and target runtime remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcSelectedPrimitives SectorLisp.WasmBridge.RawGcBoundary.raw_projection_after_mixed_gc_selected
  ```

- **raw_atom_after_mixed_gc_selected** — Construct complete actual ATOM after either original mixed-GC outcome, deriving its selected target fetch and preserving the original typed atom/cell test, complete raw state, tick and host effects. Only the actual atomic pair requires outside-interval pointers, including dangling cells above the returned frontier. Source prefix closure and target runtime remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcSelectedPrimitives SectorLisp.WasmBridge.RawGcBoundary.raw_atom_after_mixed_gc_selected
  ```

- **relocate_allocated_fields** — Prove that the same two-sided typed heap field relation survives allocating corresponding operands at any common frontier outside the copied region. All previous fields remain related and the new cell stores the related operands. No new GC tree or layout, allocation liveness or machine run is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAllocationContinuation SectorLisp.WasmBridge.RawGcBoundary.relocate_allocated_fields
  ```

- **raw_cons_after_mixed_gc_selected** — Construct complete actual CONS after either original mixed-GC outcome: derive both target fetches, allocate corresponding operands at the common frontier, and retain the whole two-sided heap field relation after allocation for later callers. Preserve the related typed result, two ticks, complete raw/name state, physical memory growth and host effects. Only selected atomic pairs require outside-interval pointers, retaining dangling cells above the returned frontier; source prefix closure, GC-entry runtime and physical room remain explicit. This primitive continuation does not establish the full recursive or initialized host theorem.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcAllocationContinuation SectorLisp.WasmBridge.RawGcBoundary.raw_cons_after_mixed_gc_selected
  ```

## WASM outside-interval raw words and actual collector continuation

- **old_pointer_outside** — Derive outside-interval typed pointers from old pointers. Outside pointers additionally include dangling cells at or beyond the compacted frontier; liveness is not asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcOutsideFetch SectorLisp.WasmBridge.RawGcBoundary.old_pointer_outside
  ```

- **fetch_atomic_old_outside** — Derive the weaker selected outside-interval duty from the earlier selected old-pointer duty. Cell fetches impose no atomic condition; the converse is not assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcOutsideFetch SectorLisp.WasmBridge.RawGcBoundary.fetch_atomic_old_outside
  ```

- **relocate_outside_pointer** — Prove exact typed pointer fixedness for atoms and cells outside the actual GC permutation interval, including unallocated cells above the compacted frontier. Neither width nor liveness is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcOutsideFetch SectorLisp.WasmBridge.RawGcBoundary.relocate_outside_pointer
  ```

- **relocate_selected_fetch_outside** — Derive the selected target fetch from actual heap correspondence and the source outcome compacted frontier. Require outside-interval pointers only for an atomic argument pair, retaining old and dangling-above-frontier pointers. No target fetch or condition on unused raw fields is supplied.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcOutsideFetch SectorLisp.WasmBridge.RawGcBoundary.relocate_selected_fetch_outside
  ```

- **decoded_pointer_outside** — Prove exact equivalence between numeric unsigned-word interval bounds and the typed outside-interval condition for every original decoder-admitted pointer. Aligned dangling cells remain admitted; neither allocation nor a width-to-liveness inference is used.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcOutsideFetch SectorLisp.WasmBridge.RawGcBoundary.decoded_pointer_outside
  ```

- **raw_fields_outside_iff** — Relate both actual raw halfword load bounds exactly to their decoded outside-interval pointer pair. The original raw field decoder, invalid-word behavior and dangling cells are retained.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcOutsideFetch SectorLisp.WasmBridge.RawGcBoundary.raw_fields_outside_iff
  ```

- **raw_selected_fields_outside** — Derive the selected typed interval duty from actual record-byte coherence, its source fetch and numeric bounds on the actual selected unsigned loads. Cell arguments need no atomic bounds. No target fetch, unchanged-field oracle or allocation premise is supplied.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcOutsideFetch SectorLisp.WasmBridge.RawGcBoundary.raw_selected_fields_outside
  ```

- **raw_eq_after_mixed_gc_words** — Construct complete actual EQ after either original mixed-GC outcome using numeric bounds on the actual current name-record unsigned loads. The target raw runtime supplies record-byte coherence and the typed selected duties are derived. Preserve the original typed result, ticks, full state and host effects, retaining dangling outside cells. Source prefix closure, target runtime and numeric bounds remain explicit; these bounds are not established for all initialized inputs.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcWordContinuation SectorLisp.WasmBridge.RawGcBoundary.raw_eq_after_mixed_gc_words
  ```

- **raw_read_application_collect_then_eq_words** — Original finite READ and all18 named application children derive order and prefix closure, while actual GC-entry record bytes and numeric selected-load bounds derive typed atomic duties. Construct complete actual native16/drop/EQ with the actual Apply result, parent frontier, final names and exact returned store/memory/world, typed EQ, closure, ticks, growth and host effects. Retain either mixed-GC outcome and outside dangling cells. No global or selected old-pointer premise, child frame or future machine run occurs. GC-entry runtime/resources/binding and numeric selected-load bounds remain explicit; universal bounds, initialization, original metadata/PRINT alias correspondence and the full recursive/host theorem remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcWordContinuation SectorLisp.WasmBridge.RawGcBoundary.raw_read_application_collect_then_eq_words
  ```

## Initialized PRINT alias source context

The original shipped module executes a concrete initialized input with frontier10007, below its untouched default limits. The original source witness below starts at the observed READ shell. These are separate evidence: concrete original source READ and formal whole-program machine correspondence remain open. See [the reproducible experiment and scope](docs/wasm-initialized-print-alias.md).

- **eq_print_alias_sources** — The actual initialized EQ symbol47, spelling EQ, nonempty arguments and source frontier above9088 admit both atom3584 and cell9088 in the same ORIGINAL finite PrintBuiltinCost execution: same final state, two ordered events and exact cost4. This is a primitive source witness, not initialized reachability.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasContext SectorLisp.WasmBridge.PrintAliasContext.eq_print_alias_sources
  ```

- **collect_kept_stopped** — From original Lisp.Keeps, fresh original heap and an old returned pointer, construct ORIGINAL HeapCollectCost with exact restored heap/frontier/pointer and cost1. No future collector run is a premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasContext SectorLisp.WasmBridge.PrintAliasContext.collect_kept_stopped
  ```

- **original_atom_print_alias** — Construct ORIGINAL NamedEvalCost for the nine-cell ATOM/PRINT/QUOTE shell, with source frontier above9088, actual EQ spelling and printer metadata. PRINT chooses cell9088 and outer ATOM returns NIL with cost20 and two events. The payload and other heap cells are unrestricted; this entry does not prove concrete source READ.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasContext SectorLisp.WasmBridge.PrintAliasContext.original_atom_print_alias
  ```

- **original_atom_print_alias_erases** — Erase the constructed named context to the unchanged ORIGINAL AssemblyLisp.Eval, preserving its NIL result, exact cost20 witness and two events. Nine shell cells, fresh heap, frontier, EQ spelling and printer metadata remain explicit; no source READ or actual whole-program machine proof is claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasContext SectorLisp.WasmBridge.PrintAliasContext.original_atom_print_alias_erases
  ```

- **observed_shell** — The adapter overlay of exactly nine observed native READ cells at frontier10007 satisfies the context shell with payload cell10001 for any background heap. This proves the adapter shape, not source READ of concrete input.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasObservedShell SectorLisp.WasmBridge.PrintAliasContext.observed_shell
  ```

- **observed_eq_spelling** — The original initialized name records plus the actually interned A record at478 give EQ spelling at symbol47. No heap assumption or oracle is required.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasObservedShell SectorLisp.WasmBridge.PrintAliasContext.observed_eq_spelling
  ```

- **observed_original_nil** — For any background heap, the exact observed nine-cell shell and original initialized records admit ORIGINAL AssemblyLisp.Eval returning NIL through the noncanonical PRINT choice, with a named cost20 witness and two events, using existing carriedMetadata. Actual native execution separately returns T. This entry does not prove original source READ or formal actual whole-program machine execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasObservedShell SectorLisp.WasmBridge.PrintAliasContext.observed_original_nil
  ```

## Original initialized READ computation and PRINT context

The reader mirror is proved sound for the unchanged original mutual READ relations and arbitrary frozen atomic fields. The concrete5000-leaf certificate is still being checked and is not part of these entries. Concrete original READ and formal actual whole-program machine execution remain open.

- **source_scan** — The finite reader mirror scan operation equals ORIGINAL scanState for arbitrary fixed atomic fields, preserving full heap, cache, names, queue and ordered echo chunks.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadCompute SectorLisp.WasmBridge.OriginalReadCompute.source_scan
  ```

- **source_intern** — The finite reader mirror intern operation equals ORIGINAL internState with its first-match records, cache update and unchanged atomic fields.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadCompute SectorLisp.WasmBridge.OriginalReadCompute.source_intern
  ```

- **source_alloc** — The finite reader mirror allocation equals ORIGINAL allocState with the exact heap write and frontier increment.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadCompute SectorLisp.WasmBridge.OriginalReadCompute.source_alloc
  ```

- **sound** — Every successful finite computational parse produces ORIGINAL ReadCost, ReadObjectCost or ReadListCost, preserving exact state, pointer, cost and ordered events. Fuel bounds recursion depth; no source or machine run is an oracle, and atomic fields remain arbitrary but frozen.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadCompute SectorLisp.WasmBridge.OriginalReadCompute.sound
  ```

- **read_sound** — Every successful read of the finite reader mirror gives an ORIGINAL ReadCost derivation with exact final state, pointer and cost, for arbitrary fixed atomic fields.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadCompute SectorLisp.WasmBridge.OriginalReadCompute.read_sound
  ```

## Original partial-field fetches and record-named GC continuation

The selected original partial view derives the raw fetch and old/outside duty. This connection preserves the distinction between corrected record-named READ and frozen original READ.

- **original_fetch_old** — A defined ORIGINAL partial atomic field pair is necessarily two atoms, so its selected old-pointer duty holds at every mark. Cell arguments require no atomic duty. Original partial-view coherence and actual source fetch remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceGcThenEq SectorLisp.WasmBridge.RawGcBoundary.original_fetch_old
  ```

- **original_collected_fetch** — The actual collected original partial-field fetch derives its exact lifted raw fetch and outside-interval duty, without raw load bounds, a target-fetch premise or a global raw atomic-field condition. Original partial coherence and selected source fetch remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceGcThenEq SectorLisp.WasmBridge.RawGcBoundary.original_collected_fetch
  ```

- **record_children_collect_then_eq** — All18 RecordNamed partial-field Evlis/Apply children, StableMetadata and initial partial coherence derive RawRecordNamed children and final partial coherence. Two actual original partial-field EQ fetches then derive raw fetches and outside duties; construct complete native16/drop/EQ for either original mixed-GC outcome, retaining exact returned runtime/result/closure/ticks/host effects. RecordNamed uses corrected READ fields; it is not the frozen original Named relation. GC-entry raw runtime/resources, metadata stability and source fetches remain explicit; full original initialization/PRINT/host scope remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceGcThenEq SectorLisp.WasmBridge.RawGcBoundary.record_children_collect_then_eq
  ```

## Original input certificates

- **ascii_append** — ASCII bounds are preserved by concatenation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasInput SectorLisp.WasmBridge.PrintAliasInput.ascii_append
  ```

- **tree_ascii** — Every structurally generated balanced A-tree is ASCII, for arbitrary depth and leaf count.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasInput SectorLisp.WasmBridge.PrintAliasInput.tree_ascii
  ```

- **tree_length** — A positive leaf count supported by the depth serializes to exactly 4*leaves-3 bytes.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasInput SectorLisp.WasmBridge.PrintAliasInput.tree_length
  ```

- **header_length** — The exact original ATOM/PRINT/QUOTE header contains 32 bytes.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasInput SectorLisp.WasmBridge.PrintAliasInput.header_length
  ```

- **header_ascii** — The exact original header satisfies the ASCII bound.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasInput SectorLisp.WasmBridge.PrintAliasInput.header_ascii
  ```

- **input_length** — The complete original 5000-leaf normalized input contains exactly 20032 BIOS keys, derived from the generic tree-length theorem.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasInput SectorLisp.WasmBridge.PrintAliasInput.input_length
  ```

- **input_ascii** — The complete original 5000-leaf input satisfies the ASCII bound, derived compositionally.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasInput SectorLisp.WasmBridge.PrintAliasInput.input_ascii
  ```

- **input_valid** — Every BIOS key of the complete original input has scan0 and ASCII at most127. No original READ run is assumed or certified by this input theorem.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasInput SectorLisp.WasmBridge.PrintAliasInput.input_valid
  ```


## Original word and punctuation scanning

- **scan_buffered_word** — A buffered ordinary word, arbitrary prefix accumulator and suffix, and a non-CR delimiter at most41 determine the exact original token, pending/cache, remaining keys and consumed count.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadWords SectorLisp.WasmBridge.OriginalReadWords.scan_buffered_word
  ```

- **scan_word** — From a whitespace pending byte, a nonempty ordinary word and non-CR delimiter at most41 determine the original scan result and exact word.length+1 consumed keys, for any suffix.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadWords SectorLisp.WasmBridge.OriginalReadWords.scan_word
  ```

- **scan_punctuation** — A buffered punctuation byte32<old<=41 is scanned as a singleton, consuming any following BIOS key as lookahead with its exact normalized pending and full cache.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadWords SectorLisp.WasmBridge.OriginalReadWords.scan_punctuation
  ```

- **read_word** — Construct ORIGINAL ReadCost for a nonempty ordinary word from its actual input queue and delimiter conditions, at exact word.length+2 cost, preserving full state, first-match interned symbol and ordered events. No scanner or reader run is a premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadWords SectorLisp.WasmBridge.OriginalReadWords.read_word
  ```


## Original READ composition

- **scan_advance_state** — One actual whitespace-repeat key followed by the child scan produces the same full original scan state as the combined scan, including ordered echo requests.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadCompose SectorLisp.WasmBridge.OriginalReadCompose.scan_advance_state
  ```

- **scan_advance_events** — One actual whitespace-repeat key contributes precisely its BIOS event prefix before the child scan events.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadCompose SectorLisp.WasmBridge.OriginalReadCompose.scan_advance_events
  ```

- **read_after_space** — An ORIGINAL ReadCost of the state after the actual whitespace-repeat key constructs the preceding ORIGINAL ReadCost with one extra tick and exact ordered BIOS prefix. This source composition theorem assumes the child source derivation, not a future machine execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadCompose SectorLisp.WasmBridge.OriginalReadCompose.read_after_space
  ```

- **list_cons_from_read** — An original READ head with a non-closing first token and an original list-tail derivation construct the original list cons, with post-tail allocation, exact pointer/state/events and cost2+headCost+tailCost. The head is consumed once.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadCompose SectorLisp.WasmBridge.OriginalReadCompose.list_cons_from_read
  ```

- **list_close** — An actual buffered right parenthesis and following BIOS key construct the ORIGINAL NIL list branch at exact cost2, retaining the normalized lookahead, cache, remaining queue and events.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadCompose SectorLisp.WasmBridge.OriginalReadCompose.list_close
  ```

## Original balanced-tree READ

- **tree_first** — Every structurally serialized balanced A-tree is nonempty, for arbitrary depth and leaf count.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadTree SectorLisp.WasmBridge.OriginalReadTree.tree_first
  ```

- **tree_first_kind** — The first byte of every serialized tree is A65 or an opening parenthesis40, with no restriction to a chosen concrete shape.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadTree SectorLisp.WasmBridge.OriginalReadTree.tree_first_kind
  ```

- **read_tree_buffered** — For every positive leaf count supported by the depth, any original buffered state, non-CR delimiter at most41 and arbitrary BIOS tail construct ORIGINAL ReadCost with exact cost11*leaves-9, frontier growth2*leaves-2 and retained delimiter/tail. The result is an atom for one leaf or cell(start+2*leaves-3) otherwise. Source constructors preserve original frozen atomic fields; no scanner/reader/machine run is a premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadTree SectorLisp.WasmBridge.OriginalReadTree.read_tree_buffered
  ```

- **read_tree_from_space** — The same generic tree from an original whitespace-pending state and actual full input queue constructs ORIGINAL ReadCost at exact cost11*leaves-8, with the same root/frontier/delimiter/tail and ordered BIOS prefix. No concrete parser computation or future source/machine derivation is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadTree SectorLisp.WasmBridge.OriginalReadTree.read_tree_from_space
  ```

- **read_tree_5000** — The complete depth16/5000-leaf buffered payload has an ORIGINAL ReadCost at54991 ticks, root cell(start+9997) and frontier start+9998, for any original state, admitted delimiter and BIOS tail. Derived from the generic structural proof without materializing a large parser computation. This does not yet prove the outer initialized ATOM/PRINT/QUOTE program or its full source/machine correspondence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadTree SectorLisp.WasmBridge.OriginalReadTree.read_tree_5000
  ```

## Original tree name-table certificates

- **intern_again** — Re-interning a spelling selects its established first match, retaining symbol, record order and frontier without a table premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadTree SectorLisp.WasmBridge.OriginalReadTree.intern_again
  ```

- **read_tree_buffered_complete** — The generic ORIGINAL balanced-tree buffered READ also has exactly the table and frontier resulting from a single intern of A, for every supported positive leaf count and arbitrary original state/delimiter/BIOS tail. Exact root, heap frontier, ticks and non-closing token are retained; repeated A leaves add no further record.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadTree SectorLisp.WasmBridge.OriginalReadTree.read_tree_buffered_complete
  ```

- **read_tree_from_space_complete** — The corresponding ORIGINAL whitespace-entry tree READ retains the same single-intern name table/frontier, exact source ticks/root/heap frontier/delimiter/tail and its non-closing first token. Every child source derivation is constructed, not assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadTree SectorLisp.WasmBridge.OriginalReadTree.read_tree_from_space_complete
  ```


## Original initialized READ and NIL branch

- **original_read** — Construct the full ORIGINAL READ of the exact normalized20032-key ATOM/PRINT/QUOTE input with5000 A leaves, from InitialSource.reader and frozen original atomic fields. It reaches rootcell10006 at55057 ticks, frontier10007, original records plus A478, finish480 and empty remaining keys. Derive all nine shell fields and heap freshness after the actual parse boundary, using original heap-frame/validity results. No complete source READ, parsed heap or future machine run is a premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasReadAssembly SectorLisp.WasmBridge.PrintAliasReadAssembly.original_read
  ```

- **original_read_then_nil** — The same concrete ORIGINAL initialized READ reaches the actual parse boundary and an ORIGINAL AssemblyLisp.Eval/NamedEvalCost branch returning NIL at20 evaluator ticks and two ordered teletype events. It preserves the original noncanonical PRINT outcome and exact original metadata condition. The separate completed shipped-WASM runtime observation returns T; formal whole-machine execution and the required full original correspondence remain open. A differing admitted source branch alone does not establish a counterexample to every refinement direction.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAliasReadAssembly SectorLisp.WasmBridge.PrintAliasReadAssembly.original_read_then_nil
  ```

## Original READ atomic-field frame

- **scan_fields** — An explicit replacement of the reader-only frozen atomic-field map commutes with original scanState, retaining cache, pending and world.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadAtomicFrame SectorLisp.WasmBridge.ReadAtomicFrame.scan_fields
  ```

- **intern_fields** — The same explicit field-map replacement commutes with original internState, retaining first-match names, frontier and cache.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadAtomicFrame SectorLisp.WasmBridge.ReadAtomicFrame.intern_fields
  ```

- **alloc_fields** — The same explicit field-map replacement commutes with original allocState, retaining the exact heap write and frontier increment.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadAtomicFrame SectorLisp.WasmBridge.ReadAtomicFrame.alloc_fields
  ```

- **read_cost_fields** — Every ORIGINAL mutually inductive READ cost derivation transports to an arbitrary fixed atomic-field map with otherwise identical states, pointer, cost and ordered BIOS events. This maps source constructors only; it neither equates different field maps nor changes the original Eval specification.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadAtomicFrame SectorLisp.WasmBridge.ReadAtomicFrame.read_cost_fields
  ```


## Original initialized native warmup and READ

- **read_source** — The exact original initialized20032-key READ supplies native31's reader-only field-transformed ReadRawFieldsCost at55057 ticks and rootcell10006. Preserve the original frozen-field source state separately, with frontier10007, original records plus A478, finish480 and empty remaining input. The final raw field map is explicit; no complete READ or future target run is a premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalInitializedNativeRead SectorLisp.WasmBridge.OriginalInitializedNativeRead.read_source
  ```

- **conditions** — All scalar source/host conditions for that native READ are discharged under untouched default limits, from actual parsed count10007 and finish480. The entire20032-key input fits the token/queue bound and fuel budget; no target execution or represented successor state is a duty.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalInitializedNativeRead SectorLisp.WasmBridge.OriginalInitializedNativeRead.conditions
  ```

- **initialized_native_read** — Construct the complete actual native31 READ from the verified restored one-page initialized store, using the exact5000-leaf input and unchanged defaults. Return the full raw evaluator state, rootcell10006/frontier10007/names+newA478/finish480, exact fuel944943/steps55057, memory growth, ordered BIOS effects and remaining stream. Caller instance equality and the admitted host bindings remain explicit; no future run or post-state representation is assumed. This READ-only entry is followed by the concrete initialized Eval22 entry; full intended correspondence remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalInitializedNativeRead SectorLisp.WasmBridge.OriginalInitializedNativeRead.initialized_native_read
  ```

- **initialized_warmup_read** — Connect actual run36 warmup to that complete native31 READ through the exact host fuel/steps writes and rule reset, retaining the initialized caller/memory/default settings and full returned READ state. These are two real native calls with an explicit JavaScript boundary, not an invented combined call. The concrete initialized Eval22 entry supplies subsequent execution; full intended correspondence remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalInitializedNativeRead SectorLisp.WasmBridge.OriginalInitializedNativeRead.initialized_warmup_read
  ```

## Initialized native PRINT alias evaluator

- **certified_atom_print** — Construct the canonical PRINT/ATOM source branch at exactly20 ticks from its actual nine-field heap shell and spelling. Derive every temporary allocation, stopped finite copy, per-node capacity and final unchanged heap, with exact EQ output. No future run or source certificate is a premise. The original NIL alias and full original correspondence remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedInitializedPrintAliasEval SectorLisp.WasmBridge.InitializedPrintAliasEval.certified_atom_print
  ```

- **initialized_source** — The exact ORIGINAL initialized20032-key READ derives the complete native evaluator certificate: rootcell10006/frontier10007/names+A478/finish480, canonical T result at20 ticks, exact EQ output and final parsed heap. Preserve the original frozen source READ separately from reader-only raw field transport. No post-READ shell oracle, complete READ or evaluator certificate is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedInitializedPrintAliasEval SectorLisp.WasmBridge.InitializedPrintAliasEval.initialized_source
  ```

- **conditions** — All scalar queue/fuel/heap/atom/output/event duties for READ55057 and Eval20 follow under unchanged default limits, with a finite peak ceiling10009/480 and the actual two-event source trace. No target execution or represented successor state is a duty.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedInitializedPrintAliasEval SectorLisp.WasmBridge.InitializedPrintAliasEval.conditions
  ```

- **initialized_read_eval** — Construct actual native31 READ and native22 Eval from the exact5000-leaf original input, restored initialized store and one-page memory, connected by the real parse host boundary. The result is T at20 evaluator ticks with EQ output and the exact parsed heap; full raw state, names, memory growth and ordered effects are retained. No successful machine run or source certificate is a premise. Full original metadata/mixed-GC/alias/host/successfailure correspondence remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedInitializedPrintAliasEval SectorLisp.WasmBridge.InitializedPrintAliasEval.initialized_read_eval
  ```

- **initialized_observations** — Derive separated parser/evaluator host observations and full final raw state from those actual calls: fuel944923/steps55077, exact parsed heap, evaluator output EQ and two ordered events. The original source READ and full actual READ/Eval Execution are retained, not replaced by runtime observations.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedInitializedPrintAliasEval SectorLisp.WasmBridge.InitializedPrintAliasEval.initialized_observations
  ```

- **initialized_warmup_read_eval** — Construct all three actual calls, run36 warmup plus native31 READ and native22 Eval, with exact intermediate fuel/steps/rules restoration and parse boundary. Default limits, original initialized input, full returned state, exact parsed heap and T/EQ result are preserved. These explicit native calls and host boundaries do not discharge the full original interpreter correspondence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedInitializedPrintAliasEval SectorLisp.WasmBridge.InitializedPrintAliasEval.initialized_warmup_read_eval
  ```

## Raw GC halfword oldness boundary

- **decoded_pointer_old_iff** — For every decoder-admitted word and arbitrary mark, typed OldPtr is equivalent to the actual word being below32768+4*mark. Allocation/liveness is not asserted, and unsigned width alone is not assumed to imply oldness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcHalfwordBoundary SectorLisp.WasmBridge.RawGcBoundary.decoded_pointer_old_iff
  ```

- **raw_fields_old_iff** — Exact necessary and sufficient oldness conditions for both selected raw halfwords at every mark. Retain the original decoder domain, cell-valued fields and the smaller-mark duties.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcHalfwordBoundary SectorLisp.WasmBridge.RawGcBoundary.raw_fields_old_iff
  ```

- **raw_fields_old** — Any coherent raw field map has all pointers old when the actual mark is at least8192, because every decoded unsigned halfword cell is below8192. No ASCII-only table, cell allocation/liveness or target fetch is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcHalfwordBoundary SectorLisp.WasmBridge.RawGcBoundary.raw_fields_old
  ```

- **raw_record_state_atomic_old** — The actual common raw runtime supplies field coherence, so mark≥8192 derives the global atomic oldness duty without any extra field-map or atomic-oldness premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcHalfwordBoundary SectorLisp.WasmBridge.RawGcBoundary.raw_record_state_atomic_old
  ```

- **raw_record_state_selected_outside** — The actual common raw state and mark≥8192 derive the selected outside-pointer duty for any source fetch in another collected heap. Collection retains the same atomic fields; no target fetch or separate numeric-load bound is supplied.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcHalfwordBoundary SectorLisp.WasmBridge.RawGcBoundary.raw_record_state_selected_outside
  ```

- **raw_eval_atomic_old** — All18 raw named source Eval preserves the large-frontier region and derives atomic oldness at its returned frontier from entry source coherence. Retain arbitrary original PRINT aliases and both mixed-GC orders; no metadata stability, successor-field oracle, liveness or machine run is assumed. Older existential source annotation remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcHalfwordBoundary SectorLisp.WasmBridge.RawGcBoundary.raw_eval_atomic_old
  ```


## Actual mixed-GC continuation above the halfword bound

- **raw_eq_after_mixed_gc_halfword** — Complete actual EQ after either original mixed-GC outcome derives both selected atomic duties from its actual common raw state and mark≥8192. Retain source fetches, typed equality, fuel/steps, full returned state and ordered host effects. The inherited actual target runtime, old-prefix closure and ordinary entry resources remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcHalfwordContinuation SectorLisp.WasmBridge.RawGcBoundary.raw_eq_after_mixed_gc_halfword
  ```

- **raw_projection_after_mixed_gc_halfword** — Complete actual CAR/CDR after either original mixed-GC outcome derives both selected atomic duties from its common raw state and mark≥8192. Both target fetches, typed relocated results, tick, full state and host effects follow; target runtime, old-prefix closure and ordinary entry resources remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcHalfwordContinuation SectorLisp.WasmBridge.RawGcBoundary.raw_projection_after_mixed_gc_halfword
  ```

- **raw_cons_after_mixed_gc_halfword** — Complete actual CONS after either original mixed-GC outcome derives both selected atomic duties from its common raw state and mark≥8192. Retain two ticks, physical allocation, memory growth, related result and the complete two-sided heap field relation for later callers. Actual target runtime, old-prefix closure and physical room remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcHalfwordContinuation SectorLisp.WasmBridge.RawGcBoundary.raw_cons_after_mixed_gc_halfword
  ```

- **raw_read_application_collect_then_eq_halfword** — Original finite READ, heap validity and all18 source children derive prefix closure and collection order, then construct actual native16/drop/EQ with no selected atomic-fetch premise when the actual source entry mark≥8192. The actual GC-entry common state supplies raw fields; exact copy/fuel/heap/host resources and bindings remain explicit. Both original mixed-GC outcomes, names, full state, memory growth and ordered effects are retained. Smaller marks and full original metadata/alias/recursive/host/successfailure correspondence remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcHalfwordContinuation SectorLisp.WasmBridge.RawGcBoundary.raw_read_application_collect_then_eq_halfword
  ```

- **EvalMemory.original_raw_field** — Same actual evaluator memory embeds every defined original atomic pair into the byte-derived raw view; no refreshed-map equality, ASCII assumption or future native execution is a premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalFieldEmbedding SectorLisp.WasmBridge.RepairedReader.EvalMemory.original_raw_field
  ```

- **ReaderMemory.original_raw_fetch** — Actual READ record-memory and original evaluator memory retain every selected frozen-map fetch in the raw record view, with exact heap identity. These actual boundary representations remain explicit; full recursive metadata transport is open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalFieldEmbedding SectorLisp.WasmBridge.RepairedReader.ReaderMemory.original_raw_fetch
  ```

## Partial-field recursive lifting

- **Partial-field record-named eval** — All18 record-named source constructors lift using only inclusion of defined fields, retaining final inclusion, exact heap/pointers, all original PRINT aliases, either mixed GC order, metadata predicate, cost and ordered events. Metadata stability and entry inclusion remain explicit. Record-named READ uses corrected partial-field refresh; this is not universal original primitive annotation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldLift SectorLisp.WasmBridge.PartialFieldLift.eval
  ```

- **Partial-field record-named evlis** — All18 record-named source constructors lift using only inclusion of defined fields, retaining final inclusion, exact heap/pointers, all original PRINT aliases, either mixed GC order, metadata predicate, cost and ordered events. Metadata stability and entry inclusion remain explicit. Record-named READ uses corrected partial-field refresh; this is not universal original primitive annotation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldLift SectorLisp.WasmBridge.PartialFieldLift.evlis
  ```

- **Partial-field record-named evcon** — All18 record-named source constructors lift using only inclusion of defined fields, retaining final inclusion, exact heap/pointers, all original PRINT aliases, either mixed GC order, metadata predicate, cost and ordered events. Metadata stability and entry inclusion remain explicit. Record-named READ uses corrected partial-field refresh; this is not universal original primitive annotation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldLift SectorLisp.WasmBridge.PartialFieldLift.evcon
  ```

- **Partial-field record-named apply** — All18 record-named source constructors lift using only inclusion of defined fields, retaining final inclusion, exact heap/pointers, all original PRINT aliases, either mixed GC order, metadata predicate, cost and ordered events. Metadata stability and entry inclusion remain explicit. Record-named READ uses corrected partial-field refresh; this is not universal original primitive annotation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldLift SectorLisp.WasmBridge.PartialFieldLift.apply
  ```

- **ReaderMemory.included** — The same actual READ record-memory and original evaluator-memory representations derive inclusion of every defined frozen source field into the current raw record view; global map equality is not required.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldLift SectorLisp.WasmBridge.PartialFieldLift.ReaderMemory.included
  ```

- **fetch** — Defined-field inclusion retains each actual selected source fetch and exact heap fields in the raw record view.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldLift SectorLisp.WasmBridge.PartialFieldLift.fetch
  ```

- **read** — Corrected record-named READ establishes final inclusion independently of the initial source map and lifts its exact metadata/cost/events to raw record READ. Metadata stability remains explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldLift SectorLisp.WasmBridge.PartialFieldLift.read
  ```

- **print** — Record-named PRINT retains defined-field inclusion, all allowed original returned aliases, exact registers, names, cost and ordered events under explicit metadata stability.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldLift SectorLisp.WasmBridge.PartialFieldLift.print
  ```

## Partial-field GC and actual continuation

- **initial_atom_fields** — Every defined field of the actual original initialized frozen source map is atom-valued; undefined offsets and raw cell fields are not restricted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldGcContinuation SectorLisp.WasmBridge.RawGcBoundary.initial_atom_fields
  ```

- **original_read_atoms** — Every finite original READ, through arbitrary nested lists, preserves atom-only defined source fields by its actual frozen-map heap frame.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldGcContinuation SectorLisp.WasmBridge.RawGcBoundary.original_read_atoms
  ```

- **initialized_read_atoms** — Every finite original READ from the actual initialized reader has atom-only defined fields, with no chosen expression, refreshed-map equality or future runtime execution premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldGcContinuation SectorLisp.WasmBridge.RawGcBoundary.initialized_read_atoms
  ```

- **record_read_atoms** — Corrected record-named READ establishes atom-only partial fields without initial map equality or metadata stability.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldGcContinuation SectorLisp.WasmBridge.RawGcBoundary.record_read_atoms
  ```

- **eval_atoms** — All18 record-named source constructors retain atom-only defined fields. Corrected READ establishes the property; PRINT, allocation, Pairlis and either original mixed GC order preserve it. No machine execution or metadata stability is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldGcContinuation SectorLisp.WasmBridge.RawGcBoundary.eval_atoms
  ```

- **evlis_atoms** — All18 record-named source constructors retain atom-only defined fields. Corrected READ establishes the property; PRINT, allocation, Pairlis and either original mixed GC order preserve it. No machine execution or metadata stability is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldGcContinuation SectorLisp.WasmBridge.RawGcBoundary.evlis_atoms
  ```

- **evcon_atoms** — All18 record-named source constructors retain atom-only defined fields. Corrected READ establishes the property; PRINT, allocation, Pairlis and either original mixed GC order preserve it. No machine execution or metadata stability is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldGcContinuation SectorLisp.WasmBridge.RawGcBoundary.evcon_atoms
  ```

- **apply_atoms** — All18 record-named source constructors retain atom-only defined fields. Corrected READ establishes the property; PRINT, allocation, Pairlis and either original mixed GC order preserve it. No machine execution or metadata stability is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldGcContinuation SectorLisp.WasmBridge.RawGcBoundary.apply_atoms
  ```

- **partial_fetch_old** — Atom-only defined source fields give each actual selected atomic fetch the old duty at every GC mark; heap-cell operands require no atomic duty.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldGcContinuation SectorLisp.WasmBridge.RawGcBoundary.partial_fetch_old
  ```

- **partial_collected_fetch** — Defined-field inclusion and atom-only source fields derive the exact lifted selected fetch and outside duty after either original collection, at every mark; no target fetch or global refreshed-map equality is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldGcContinuation SectorLisp.WasmBridge.RawGcBoundary.partial_collected_fetch
  ```

- **partial_children_collect_then_eq** — All18 record-named application children with defined-field inclusion and atom-only source fields construct actual native16/drop/EQ after either original mixed-GC outcome. The caller derives final inclusion/atom-only fields and both selected duties, retaining exact names, related typed results, full raw state, closure, memory growth and ordered effects. Metadata stability, actual GC-entry representation and finite runtime/resources remain explicit. Record-named READ is corrected partial-field semantics; full original primitive annotation/alias/host/successfailure correspondence remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldGcContinuation SectorLisp.WasmBridge.RawGcBoundary.partial_children_collect_then_eq
  ```

- **initial_field_inclusion** — The same actual initialized memory derives inclusion of the entire original frozen atomic-field domain into the raw view of all original ordered records. No source-map equality, selected finite expression, ASCII projection, metadata witness or future runtime execution is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPartialFieldGcContinuation SectorLisp.WasmBridge.RawGcBoundary.initial_field_inclusion
  ```

## Original native READ field boundary

- **read_correct** — Every original finite READ constructs actual native31 with exact state, frozen atomic map, names, bytes frame and ordered I/O. The same final memory derives defined-field inclusion and atom-only fields. Entry memory/domain, atom-only initial fields and finite resource/host inputs remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadBoundary SectorLisp.WasmBridge.RepairedReader.OriginalReadBoundary.read_correct
  ```

- **initialized_read** — Every finite original READ under every admitted browser option constructs native31 from actual initialized memory and closures, retaining the frozen source map and deriving inclusion/atom-only duties. Only ordinary source-size, fuel and host capacities remain explicit; no chosen expression, refreshed-map equality or successful future run is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadBoundary SectorLisp.WasmBridge.RepairedReader.OriginalReadBoundary.initialized_read
  ```

- **initialized_read_lift_eval** — Actual initialized original READ supplies entry inclusion and atom-only fields for all18 record-named Eval branches, deriving the exact raw source child and both final duties while retaining all original PRINT aliases and both mixed-GC orders. This is a source lift after native31; native22 and arbitrary original metadata annotation are not claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadBoundary SectorLisp.WasmBridge.RepairedReader.OriginalReadBoundary.initialized_read_lift_eval
  ```

- **initialized_warmup_read** — Every admitted browser setting and finite original READ constructs both actual warmup36 and native31, separated by exact fuel/steps restoration and host rule reset. Full original frozen-map state, memory and ordered observations are retained; scalar capacities and host duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadBoundary SectorLisp.WasmBridge.RepairedReader.OriginalReadBoundary.initialized_warmup_read
  ```

- **original_warmup_read** — Every finite original initialized READ derives its own source-only cost, then constructs actual warmup36 and native31 under ordinary source-size/fuel/host duties. No named-cost certificate, selected expression, refreshed source map, future run or post-state representation is a premise. Full interpreter metadata/native22/failure coverage remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalReadBoundary SectorLisp.WasmBridge.RepairedReader.OriginalReadBoundary.original_warmup_read
  ```

## Original PRINT across mixed GC

- **object_cost** — Every original finite atom/name/list PRINT object derivation transports across the node permutation, retaining exact incoming/outgoing raw registers, ordered requests and tick cost. Only the forward heap-field relation is required.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedMixedGcPrintTransport SectorLisp.WasmBridge.RawGcBoundary.MixedPrint.object_cost
  ```

- **list_cost** — Original proper, cell-tail and dotted PRINT lists retain exact registers, ordered requests and costs under heap-field transport; no target PRINT derivation or atomic-field fixedness is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedMixedGcPrintTransport SectorLisp.WasmBridge.RawGcBoundary.MixedPrint.list_cost
  ```

- **arguments_cost** — The original NIL/non-NIL argument marker and initial CR are preserved under pointer relocation, retaining incoming DX and complete recursive PRINT observations.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedMixedGcPrintTransport SectorLisp.WasmBridge.RawGcBoundary.MixedPrint.arguments_cost
  ```

- **builtin_cost** — Complete original PRINT transports to the other heap with every chosen returned alias unchanged, exact cost/events and full state components. Common frontier and incoming world/registers are explicit; the returned alias is not asserted equal to its relocation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedMixedGcPrintTransport SectorLisp.WasmBridge.RawGcBoundary.MixedPrint.builtin_cost
  ```

- **alias_live** — Every original PRINT alias remains live after the node permutation at the common compacted frontier; no global sixteen-bit heap window is imposed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedMixedGcPrintTransport SectorLisp.WasmBridge.RawGcBoundary.MixedPrint.alias_live
  ```

- **alias_registers_iff** — At the same actual PRINT return registers, a relocated typed alias is allowed exactly when its original sixteen-bit encoding agrees. Liveness follows from the common frontier; encoding agreement does not assert typed pointer equality.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedMixedGcPrintTransport SectorLisp.WasmBridge.RawGcBoundary.MixedPrint.alias_registers_iff
  ```

- **builtin_mapped_alias** — Complete original PRINT can return the relocated alias under the exact raw-register encoding duty, with full state/cost/events retained. The unconditional unchanged-alias entry still retains every original outcome.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedMixedGcPrintTransport SectorLisp.WasmBridge.RawGcBoundary.MixedPrint.builtin_mapped_alias
  ```

- **mixed_gc_builtin** — Any two genuine original mixed-GC outcomes transport complete original recursive PRINT with the same chosen alias and full state/cost/I-O. Original old-prefix closure and an old environment derive heap and DX duties; no target PRINT or future native run is a premise. The alias itself is not silently relocated.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedMixedGcPrintTransport SectorLisp.WasmBridge.RawGcBoundary.MixedPrint.mixed_gc_builtin
  ```

- **mixed_gc_builtin_same_dx** — Any two genuine original mixed-GC outcomes retain arbitrary original incoming DX and every returned alias, exact cost/I-O and full state, without an old-environment premise. The environment operand stays unchanged; its typed relocation is a separate duty. Original old-prefix closure remains explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedMixedGcPrintTransport SectorLisp.WasmBridge.RawGcBoundary.MixedPrint.mixed_gc_builtin_same_dx
  ```

## Actual GC and original PRINT continuation

- **raw_collect_then_print_alias** — Construct actual native16/drop/Apply19 PRINT after either original mixed-GC outcome, with the exact zero-extended original AX and full raw state/memory/ordered effects. The original chosen alias and canonical decoded result are both retained as source outcomes; no PrintResultFits, global heap window, target run/state or synthetic callee is assumed. GC-entry runtime, finite copy/fuel/peak/host room, old-prefix closure, old environment and one selected atomic-fetch duty remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawGcThenPrint SectorLisp.WasmBridge.RawGcBoundary.raw_collect_then_print_alias
  ```

## Original READ and application children to GC PRINT

- **print_cost_field_lift** — Every original finite PRINT derivation retains its chosen alias, raw return registers, cost, ordered events and final state when replacing only the atomic-field view. Neither metadata stability nor defined-field inclusion is required.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadChildrenGcThenPrint SectorLisp.WasmBridge.RawGcBoundary.print_cost_field_lift
  ```

- **raw_read_application_collect_then_print** — Original READ and every raw named application child derive collection order and prefix closure before actual native16/drop/Apply19 PRINT. Either original mixed-GC outcome and every chosen alias are retained with exact AX/full raw state/ordered effects. GC-entry runtime/resources, old environment and the one selected atomic-fetch duty remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadChildrenGcThenPrint SectorLisp.WasmBridge.RawGcBoundary.raw_read_application_collect_then_print
  ```

- **partial_children_collect_then_print** — All18 record-named children derive the actual selected raw fetch and atomic duty from entry defined-field inclusion and atom-only fields. Original READ derives closure/order, and finite PRINT lifts without a metadata duty. Actual GC/PRINT has exact AX and full state/effects; metadata stability, entry field invariants, old environment and GC-entry runtime/resources remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadChildrenGcThenPrint SectorLisp.WasmBridge.RawGcBoundary.partial_children_collect_then_print
  ```

- **original_native_read_children_collect_then_print** — The same completed original native31 return supplies entry field inclusion and atom-only invariants; its original READ cost derives erased READ/prefix closure. All18 source children then lead to actual native16/drop/Apply19 PRINT with exact AX and full state/effects. No initial field/selected-atomic/closed-prefix/order premise is needed. The intervening source children are lifted, rather than claimed to be machine runs; metadata stability, old environment and actual GC-entry runtime/resources remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadChildrenGcThenPrint SectorLisp.WasmBridge.RawGcBoundary.original_native_read_children_collect_then_print
  ```

## Actual application and ordinary Eval with mixed GC

- **mixed_finite_copy_match** — Any original mixed-order HeapCollectCost and finite native copy derive exact equal cost plus common node/frontier, root relocation and every two-sided heap-field correspondence. Old-prefix closure and mark/base order are explicit; no equality to a car-first source heap is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedApplication SectorLisp.WasmBridge.RawGcBoundary.mixed_finite_copy_match
  ```

- **raw_evaluation_application_mixed_collected** — Construct full actual application20, both child calls, collect16 and real caller return for any original mixed-GC outcome. The original heap/root are matched to the actual heap/root by an explicit bijection, with the exact original cost and full raw state/fuel/steps/memory/ordered observations. Two same-contract Evlis/Apply child IHs, old-prefix closure, finite copy and peak capacity remain explicit; exact car-first source identity and a collector IH are not premises.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedApplication SectorLisp.WasmBridge.RawGcBoundary.raw_evaluation_application_mixed_collected
  ```

- **raw_evaluation_ordinary_mixed_collected** — Construct the full ordinary Eval22/native21/application20/collect16 path and original caller return for either original mixed-GC outcome, retaining exact cost and two-sided root/field correspondence. The two same-contract child IHs and ordinary finite-copy/prefix/resource duties remain explicit. Full all18 recursive heap-relating IHs, original metadata and PRINT/host scope remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawMixedApplication SectorLisp.WasmBridge.RawGcBoundary.raw_evaluation_ordinary_mixed_collected
  ```

## Original initialized PRINT and exact certificate incompleteness

- **certified_print_fits** — Every PRINT node in the existing exact all18 RawRecordCertifiedApplyCost relation necessarily satisfies PrintResultFits. This is a property of that certificate scheme, not a restriction on the original source specification.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalCertificateGap SectorLisp.WasmBridge.OriginalCertificateGap.certified_print_fits
  ```

- **original_read_print_certificate_gap** — Construct the complete original initialized READ of the existing 5000-leaf input, then an original PRINT admitting atom3584 and cell9088 at the same state/cost/events. Any ample ordinary ceiling certifies the canonical atom; no ceiling can certify the original cell alias in the existing exact all18 relation. No READ/post-heap/future-run premise or experiment replay is used. This is certificate incompleteness, not a runtime counterexample for every refinement direction.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalCertificateGap SectorLisp.WasmBridge.OriginalCertificateGap.original_read_print_certificate_gap
  ```

- **exact_apply_certificate_not_complete** — Even with ample ordinary capacities, universal exact-certificate existence for the original allowed PRINT Apply relation is false. The actual original initialized READ witness supplies the admitted cell9088 branch, which the certificate scheme excludes. Erasure alone cannot close the full original scope; all18 source/machine refinement still needs its intended quantifier direction and a different proof.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalCertificateGap SectorLisp.WasmBridge.OriginalCertificateGap.exact_apply_certificate_not_complete
  ```

## Recursive heap pairing after mixed GC

- **heap_pairing_refl** — Identity pairing preserves the complete heap and frontier, including absent cells, without adding a width or liveness premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedHeapPairing SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_refl
  ```

- **heap_pairing_trans** — Compose successive heap bijections while preserving previously relocated cells and exact future-allocation identity; no physical-layout equality is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedHeapPairing SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_trans
  ```

- **heap_pairing_fetch** — Every selected Lisp heap fetch has exactly paired pointer fields; the converse and atomic/NIL fetch failure are retained. No atomic-field map is substituted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedHeapPairing SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_fetch
  ```

- **heap_pairing_alloc** — Both actual next-address allocations extend the heaps with paired fields and preserve the same bijection/frontier. Existing writes are handled exactly; no freshness, global width or liveness premise is added.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedHeapPairing SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_alloc
  ```

- **heap_pairing_assoc** — Every finite association lookup follows corresponding environment/binding cells at the exact original cost and returned pointer; inequality follows from the bijection.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedHeapPairing SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_assoc
  ```

- **heap_pairing_pairlis** — Every finite parameter-binding derivation performs both allocations at corresponding future addresses, retaining exact cost, returned environment and full final heap pairing. This supports anonymous Apply source binding transport; it does not assume or prove a machine child run.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedHeapPairing SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_pairlis
  ```

- **mixed_collection_heap_pairing** — The actual mixed-GC root/two-sided field match supplies the recursive heap pairing directly, including its exact paired root and identity beyond the common frontier. This connects actual collection outcomes to later allocation and binding transport.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedHeapPairing SectorLisp.WasmBridge.RawGcBoundary.mixed_collection_heap_pairing
  ```

- **heap_pairing_cut** — A bijection fixing future addresses preserves every later old-prefix cut, carrying the saved caller GC mark through allocations without equating old physical addresses.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedHeapPairing SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_cut
  ```

- **heap_pairing_closed** — Two-sided pairing carries old-prefix closure through an explicitly preserved cut, including a saved mark below the current allocation frontier. No equality of old layouts or condition on unused atomic fields is added.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedHeapPairing SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_closed
  ```

## Paired original logical and executable copy

- **heap_pairing_empty** — Two-sided heap pairing preserves absent cells, including the exact guard needed for actual executable copy freshness. No global width or liveness assumption is added.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedLogicalCopy SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_empty
  ```

- **paired_logical_copy_cost** — Every finite original logical copy in either recursive order transports paired immutable sources and destinations at the same cost, with the complete final heap pairing and mapped root. The saved mark cut is explicit. No target result or run is a premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedLogicalCopy SectorLisp.WasmBridge.RawGcBoundary.paired_logical_copy_cost
  ```

- **paired_logical_copy** — Every uncosted original logical copy supplies its own cost derivation and retains both recursive orders, the complete final heap pairing and mapped root over paired sources and destinations.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedLogicalCopy SectorLisp.WasmBridge.RawGcBoundary.paired_logical_copy
  ```

- **paired_executable_copy** — Every successful actual fuel-bounded copy transports paired sources and destinations with the same fuel, checked freshness guards, both actual recursive calls and complete final heap/root pairing. This executable uses its native car-first order; the original logical theorems retain both orders. Compaction and the full all18 machine contract remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedLogicalCopy SectorLisp.WasmBridge.RawGcBoundary.paired_executable_copy
  ```

## Paired compaction and finite native collection

- **compact_pair_map_bijective** — The old permutation patched with identity above the saved mark is a complete bijection when the original map preserves that cut.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedCompaction SectorLisp.WasmBridge.RawGcBoundary.compact_pair_map_bijective
  ```

- **compact_pair_map_old** — Every old closed pointer retains its original permutation after patching the compacted suffix.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedCompaction SectorLisp.WasmBridge.RawGcBoundary.compact_pair_map_old
  ```

- **compact_pair_renumber** — Actual compaction renumbering commutes with the patched pairing on old or copied references. Discarded evaluation references are excluded by the copy invariant, without a global width restriction.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedCompaction SectorLisp.WasmBridge.RawGcBoundary.compact_pair_renumber
  ```

- **paired_compact_heap** — The complete actual compacted heaps are paired, including absent cells, old closed fields, copied fields and the exact frontier. Old cells retain their permutation; the compacted suffix is fixed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedCompaction SectorLisp.WasmBridge.RawGcBoundary.paired_compact_heap
  ```

- **resolved_ref_allowed** — Every valid reference of an actual allocation plan is old or in its copied occurrence interval, including opaque old references and shared source values.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedCompaction SectorLisp.WasmBridge.RawGcBoundary.resolved_ref_allowed
  ```

- **laid_out_copied_fields** — Every actual copied field derives its old-or-copied reference bound from the original allocation layout, with both recursive traversal orders retained.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedCompaction SectorLisp.WasmBridge.RawGcBoundary.laid_out_copied_fields
  ```

- **laid_out_root_allowed** — The actual allocation-layout root derives the same old-or-copied bound; no represented tree or output liveness premise is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedCompaction SectorLisp.WasmBridge.RawGcBoundary.laid_out_root_allowed
  ```

- **paired_heap_collect_cost** — Every original finite costed collection transports paired source heaps through both logical traversal orders and real compaction, retaining exact cost, frontier, complete heap pairing and mapped compacted root. Saved-mark cut, source old closure and allocation order are explicit; no target result/run is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedCompaction SectorLisp.WasmBridge.RawGcBoundary.paired_heap_collect_cost
  ```

- **paired_heap_collect** — Every uncosted original collection supplies its own cost derivation and transports the real compacted heap/frontier/root. Both original traversal orders and all permitted old-cell permutations remain represented.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedCompaction SectorLisp.WasmBridge.RawGcBoundary.paired_heap_collect
  ```

- **paired_heap_collect_finite_native** — Every finite original mixed collection constructs a finite actual native car-first copy over the paired source heap. The patched compaction map and actual traversal-layout permutation compose into the complete output pairing, exact root and tick cost. No target copy/run/result is a premise. Source freshness and old closure are explicit; full all18 machine recursion, metadata and host correctness remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedCompaction SectorLisp.WasmBridge.RawGcBoundary.paired_heap_collect_finite_native
  ```

## Paired native collection and complete caller returns

- **raw_state_heap_fresh** — Actual evaluator memory domain derives source-heap freshness at the current frontier without an additional width or liveness assumption.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedNativeCollector SectorLisp.WasmBridge.RawGcBoundary.raw_state_heap_fresh
  ```

- **heap_pairing_source_fresh** — Freshness transfers backwards through the complete heap pairing with future allocation addresses fixed at the shared frontier.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedNativeCollector SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_source_fresh
  ```

- **paired_collection_peak** — The original compacted frontier and actual copy lower bound determine the scratch peak. A compacted final ceiling is not substituted for scratch capacity.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedNativeCollector SectorLisp.WasmBridge.RawGcBoundary.paired_collection_peak
  ```

- **raw_paired_collect_simulation** — Every original finite mixed collection over a paired source heap constructs native16 and its complete BrowserRun/raw state/fuel/steps/memory growth/effects/remaining input, plus the full original-output heap pairing and mapped return root. No target copy/result/run is assumed. Actual GC-entry RawInputs, saved cut/old closure, encoded mapped input and an original scratch peak certificate remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedNativeCollector SectorLisp.WasmBridge.RawGcBoundary.raw_paired_collect_simulation
  ```

- **raw_evaluation_application_paired_collected** — Complete actual application20 constructs both existing same-contract children, native16 and its real caller return. The arbitrary original GC starts from a different paired heap and mapped child result; full post-GC heap/root pairing, raw state/fuel/steps/growth and ordered observations are retained. No target copy/state or collector IH is assumed. The two existing exact child contracts still require general all18 integration.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedNativeCollector SectorLisp.WasmBridge.RawGcBoundary.raw_evaluation_application_paired_collected
  ```

- **raw_evaluation_ordinary_paired_collected** — Complete ordinary Eval22/native21/application20/native16 includes both caller returns, retaining arbitrary original post-collection heap/root pairing and complete raw state/fuel/steps/growth/effects/input. Existing exact child contracts and paired GC-entry/resource duties remain explicit; the universal all18 relating induction, original metadata and arbitrary PRINT alias quantifiers are open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedNativeCollector SectorLisp.WasmBridge.RawGcBoundary.raw_evaluation_ordinary_paired_collected
  ```

## Paired original fields and actual base branches

- **paired_original_atomic_fields** — Only defined original atomic fields transport from partial inclusion and atom-only shape to actual raw-record coherence. The original frozen map is not equated with the complete raw field map.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrimitives SectorLisp.WasmBridge.RawGcBoundary.paired_original_atomic_fields
  ```

- **paired_original_fetch** — Every selected original fetch transports exactly: heap cells use the full bijection, atomic fields use only the original defined partial domain and actual raw-state coherence.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrimitives SectorLisp.WasmBridge.RawGcBoundary.paired_original_fetch
  ```

- **paired_atom_result** — Typed ATOM classification and its exact truth result commute with any pointer map.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrimitives SectorLisp.WasmBridge.RawGcBoundary.paired_atom_result
  ```

- **paired_eq_result** — Typed EQ and exact truth values commute with an injective heap map without equating physical pointer encodings.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrimitives SectorLisp.WasmBridge.RawGcBoundary.paired_eq_result
  ```

- **raw_paired_symbol** — Every finite original association lookup supplies actual paired-heap Eval22 with exact cost, mapped return and full common raw-state/resources/observations. No child or target run is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrimitives SectorLisp.WasmBridge.RawGcBoundary.raw_paired_symbol
  ```

- **raw_paired_quote** — Original QUOTE transports both fetches, including partial atomic argument fields, and constructs actual Eval22 with mapped value and the full common contract. No callee or future state is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrimitives SectorLisp.WasmBridge.RawGcBoundary.raw_paired_quote
  ```

- **raw_paired_apply_atom** — Complete actual paired ATOM retains original dispatch and selected fetches, mapped result, exact cost and the full common raw-state/resources/observations. Original atomic fields require only partial inclusion and atom-only shape; no successor-state or callee-run premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrimitives SectorLisp.WasmBridge.RawGcBoundary.raw_paired_apply_atom
  ```

- **raw_paired_apply_eq** — Complete actual paired EQ retains original dispatch and selected fetches, mapped result, exact cost and the full common raw-state/resources/observations. Original atomic fields require only partial inclusion and atom-only shape; no successor-state or callee-run premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrimitives SectorLisp.WasmBridge.RawGcBoundary.raw_paired_apply_eq
  ```

- **raw_paired_apply_car** — Complete actual paired CAR retains original dispatch and selected fetches, mapped result, exact cost and the full common raw-state/resources/observations. Original atomic fields require only partial inclusion and atom-only shape; no successor-state or callee-run premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrimitives SectorLisp.WasmBridge.RawGcBoundary.raw_paired_apply_car
  ```

- **raw_paired_apply_cdr** — Complete actual paired CDR retains original dispatch and selected fetches, mapped result, exact cost and the full common raw-state/resources/observations. Original atomic fields require only partial inclusion and atom-only shape; no successor-state or callee-run premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrimitives SectorLisp.WasmBridge.RawGcBoundary.raw_paired_apply_cdr
  ```

- **raw_paired_apply_cons** — Complete actual paired CONS retains original dispatch and selected fetches, mapped result, exact cost and the full common raw-state/resources/observations. Original atomic fields require only partial inclusion and atom-only shape; no successor-state or callee-run premise. Both actual future-address allocations preserve the complete original/target heap pairing and original allocation ceiling.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrimitives SectorLisp.WasmBridge.RawGcBoundary.raw_paired_apply_cons
  ```

## Saved-map continuity across native collection

- **saved_pair_map_trans** — Compose original old-address mappings across successive child collections.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedSavedPairing SectorLisp.WasmBridge.RawGcBoundary.saved_pair_map_trans
  ```

- **saved_pair_map_mono** — Retain every smaller saved prefix from a larger continuity certificate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedSavedPairing SectorLisp.WasmBridge.RawGcBoundary.saved_pair_map_mono
  ```

- **saved_pair_pointer** — Every opaque saved old pointer retains its exact mapped value, including atoms; no allocation or represented tree is required.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedSavedPairing SectorLisp.WasmBridge.RawGcBoundary.saved_pair_pointer
  ```

- **saved_pair_cut** — A bijective original map and injective current map retain the saved cut when old-map continuity is explicit. A later current frontier is insufficient.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedSavedPairing SectorLisp.WasmBridge.RawGcBoundary.saved_pair_cut
  ```

- **mixed_collection_pairing_old** — The actual traversal-layout bijection fixes the entire old prefix and future addresses while retaining complete heap and root pairing.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedSavedPairing SectorLisp.WasmBridge.RawGcBoundary.mixed_collection_pairing_old
  ```

- **paired_heap_collect_native_saved** — Every finite original mixed collection constructs the finite native copy and complete output heap/root/cost pairing, while preserving the incoming map below the saved mark. Both original orders remain represented; no target copy/run is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedSavedPairing SectorLisp.WasmBridge.RawGcBoundary.paired_heap_collect_native_saved
  ```

- **raw_paired_collect_saved** — Complete native16 preserves saved old-map continuity alongside actual BrowserRun, full raw state/fuel/steps/growth/effects/input and original heap/root pairing. Actual RawInputs derive freshness; closure/cut/encoding/original peak remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedSavedPairing SectorLisp.WasmBridge.RawGcBoundary.raw_paired_collect_saved
  ```

- **saved_pair_current_fetch** — Current post-child fetch uses the original saved pointer encoding and current mapped fields, supporting Evcon refetch without assuming pre-child field equality. Original partial fields use inclusion and atom-only shape.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedSavedPairing SectorLisp.WasmBridge.RawGcBoundary.saved_pair_current_fetch
  ```

- **saved_pair_current_assoc** — Association lookup after a child consumes the saved environment and current mapped result at the original finite cost.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedSavedPairing SectorLisp.WasmBridge.RawGcBoundary.saved_pair_current_assoc
  ```

- **saved_pair_allocation** — Evlis final allocation consumes an earlier mapped head and current tail, retaining complete final heap/root pairing through saved-map continuity below the tail child mark.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedSavedPairing SectorLisp.WasmBridge.RawGcBoundary.saved_pair_allocation
  ```

- **saved_pair_current_pairlis** — Anonymous Apply parameter binding consumes saved parameters/environment and current arguments, retaining both allocations per binding, exact cost/environment and full final heap pairing. Full all18 machine induction remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedSavedPairing SectorLisp.WasmBridge.RawGcBoundary.saved_pair_current_pairlis
  ```

## Heap-relating Evlis child composition

The shared conditional contract returns an actual state and updated map, complete heap pairing, original partial-field inclusion/atom-only shape, equal source cache/world, and saved entry-map continuity. Both children quantify over the same full actual machine resources. This does not choose the pending PRINT refinement quantifiers or prove all18 constructors.

- **evlis_native_cons_composition** — Actual native17 entry, two finite child runs, alloc12 and full caller return, without typed target Eval/Evlis derivations or an allocation-run premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvlisNative SectorLisp.WasmBridge.RepairedReader.evlis_native_cons_composition
  ```

- **trace** — Paired source/actual BIOS worlds transport the original prefix trace to the actual child states; no heap invariance is inferred from source I/O.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvaluationSimulation SectorLisp.WasmBridge.RawGcBoundary.PairedEvaluationState.trace
  ```

- **alloc** — Allocation combines the earlier saved head with the current tail, preserving complete heap/root pairing, cache/world equality and the original partial atomic-field view.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvaluationSimulation SectorLisp.WasmBridge.RawGcBoundary.PairedEvaluationState.alloc
  ```

- **paired_evaluation_evlis_cons** — Two uniform heap-relating child IHs construct complete native17/alloc12/caller execution with actual post-state, mapped root, exact fuel/steps, memory growth, ordered effects/input and saved-map continuity. Saved tail/environment/head, source trace/frontier and allocation capacity remain explicit; this is not full all18 correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvlis SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_evlis_cons
  ```

## Paired resolve and conditional callers

These induction steps consume the existing shared conditional heap-relating contract. Every child quantifies over actual heaps/maps and full machine resources; target future states or particular runs are not inputs. Original source trace, current fetch, saved-pointer/frontier and metadata/capacity duties remain separate. Full all18 mutual discharge, pending original PRINT refinement quantifiers and admitted host/successfailure remain open.

- **paired_evaluation_resolve** — Original finite AssocCost transports through complete heap pairing to actual lookup; the same uniform heap-relating Apply child constructs native19 and full caller return with final map/pairing/state, exact counters and observations.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedResolve SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_resolve
  ```

- **paired_evaluation_evcon_predicate** — Original entry fetches use the initial map; current post-predicate fields use the updated map and saved clauses pointer. One uniform predicate IH constructs actual guardless18/refetch/local-label context, full state and later-child host/fuel resources. Old clauses, original source trace and current source fetch remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvcon SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_evcon_predicate
  ```

- **paired_pointer_non_nil** — Address maps preserve typed non-NIL independently of physical pointer encodings or a heap window.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvconCases SectorLisp.WasmBridge.RawGcBoundary.paired_pointer_non_nil
  ```

- **paired_evaluation_evcon_selected** — Two same-contract heap-relating IHs construct actual current-clause/body fetches, hit7, Eval22 and caller return. Saved environment and final map continuity retain full pairing/raw state/counters/growth/ordered effects/input; original source trace/current fetch/old pointers/frontier remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvconCases SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_evcon_selected
  ```

- **paired_evaluation_evcon_skipped** — Two same-contract heap-relating IHs construct actual current tail, hit8, recursive18 and both early-return labels. Saved environment and final map continuity retain full pairing/raw state/counters/growth/ordered effects/input; original source trace/current fetch/old pointers/frontier remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvconCases SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_evcon_skipped
  ```

- **paired_evaluation_conditional** — Original COND node transports to the actual mapped address; a uniform heap-relating Evcon IH constructs native22/tick/native21/dynamic increment/COND18 and both caller returns, retaining full final pairing/map/state/counters/growth/observations.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedConditional SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_conditional
  ```

## Paired induction bases and collected application

These results use the same general heap-relating child contract as Evlis, Resolve and Evcon/COND. Nine actual base cases discharge their recursive child duty entirely. Collection retains the parent saved mark rather than pretending that the whole GC-entry prefix is stable. Full original all18 source invariants, READ/PRINT metadata and refinement direction, anonymous Apply and admitted host/successfailure remain open. These declarations are not a completion count.

- **PairedEvaluationResult.same_map** — A completed same-map actual run supplies the full shared paired result with reflexive saved-map continuity, including heaps changed by paired allocation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedBaseCases SectorLisp.WasmBridge.RawGcBoundary.PairedEvaluationResult.same_map
  ```

- **paired_evaluation_eval_nil** — Actual native22 NIL supplies the shared general paired contract without a child IH.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedBaseCases SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_eval_nil
  ```

- **paired_evaluation_evlis_nil** — Actual native17 NIL supplies the shared general paired contract without a child IH.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedBaseCases SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_evlis_nil
  ```

- **paired_evaluation_symbol** — Every original finite symbol lookup constructs actual Eval/Assoc calls and the shared paired result at the same cost; no child IH remains.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedBaseCases SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_symbol
  ```

- **paired_evaluation_quote** — Original QUOTE selected cell/atomic fields construct native22 and the shared paired result; original partial fields are retained without a child IH.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedBaseCases SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_quote
  ```

- **paired_evaluation_apply_atom** — Original ATOM dispatch/selected fetch constructs the full general paired base case and exact mapped typed result; no child IH remains.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedBaseCases SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_apply_atom
  ```

- **paired_evaluation_apply_eq** — Original EQ dispatch/two selected fetches and an injective heap map construct the full general paired base case and typed truth result; no child IH remains.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedBaseCases SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_apply_eq
  ```

- **paired_evaluation_apply_car** — Original CAR dispatch/argument and field fetches construct the full general paired base case with mapped result; no child IH remains.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedBaseCases SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_apply_car
  ```

- **paired_evaluation_apply_cdr** — Original CDR dispatch/argument and field fetches construct the full general paired base case with mapped result; no child IH remains.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedBaseCases SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_apply_cdr
  ```

- **paired_evaluation_apply_cons** — Original CONS constructs actual allocation, complete output heap/root pairing and the full shared paired contract with unchanged map. Original capacity remains explicit; no child IH remains.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedBaseCases SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_apply_cons
  ```

- **paired_collection_result** — Every original finite mixed collection constructs native16 and the shared full paired result, preserving the saved PARENT entry mark through incoming and collection maps. Actual inputs derive freshness; source cut/closure/order/peak remain explicit. No target copy/state/run or collector IH is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedCollectionResult SectorLisp.WasmBridge.RawGcBoundary.paired_collection_result
  ```

- **paired_evaluation_application** — Two SAME general heap-relating IHs construct native20, saved pre-Evlis function/environment, both actual child calls, native16 from the original mixed collection, and full caller return. Final full pairing/map/raw state/counters/growth/observations and saved parent-map continuity are retained; source frontiers/closure/peak/traces remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedApplication SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_application
  ```

- **paired_evaluation_ordinary** — The SAME general application IH supplies actual mapped ordinary Eval22/native21/dynamic increment and both caller returns with final full paired result, including an unspecified actual final heap. Original dispatch/fetch duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedOrdinary SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_ordinary
  ```

## Paired anonymous Apply and READ

Anonymous Apply now consumes the SAME general paired child contract after constructing original Pairlis on the actual heap. READ transports every finite original parser cost through all five mutual constructors, then constructs real native31 and full READ Apply19 with mapped results and complete output heap/name/raw-state/observation contracts. Original partial atomic fields are retained; the actual raw view follows the decoder. Source validity/liveness/capacity and original metadata inclusion, PRINT refinement/alias duties and admitted host/successfailure remain open. These proofs do not close the full all18 or program checkboxes.

- **paired_live_pointer_encoded** — A filled original heap and source pointer liveness derive actual mapped environment encoding from raw memory, with no encoded relocated pointer premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedAnonymous SectorLisp.WasmBridge.RawGcBoundary.paired_live_pointer_encoded
  ```

- **paired_original_fetch_changed_data** — CURRENT original body fetches transport through completed binding heap pairing and the initial partial atomic record view, without a future raw machine state.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedAnonymous SectorLisp.WasmBridge.RawGcBoundary.paired_original_fetch_changed_data
  ```

- **paired_evaluation_anonymous** — Original finite Pairlis constructs all actual binding allocations and CURRENT body fetches, then the SAME general paired Eval child constructs full native19/caller return and final pairing, saved parent-map continuity, counters, growth and ordered observations. Source validity/liveness/binding capacity remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedAnonymous SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_anonymous
  ```

- **PairedReaderState.scan** — Scanning shared keys preserves complete paired heaps, cache/world, records, finish and pending without equating original atomic field maps.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedRead SectorLisp.WasmBridge.RawGcBoundary.PairedReaderState.scan
  ```

- **PairedReaderState.intern** — Interning preserves paired heaps and exact names/cache/world while retaining the original partial atomic fields.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedRead SectorLisp.WasmBridge.RawGcBoundary.PairedReaderState.intern
  ```

- **PairedReaderState.alloc** — Actual parser allocation preserves mapped fields, complete output pairing and the fixed future root.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedRead SectorLisp.WasmBridge.RawGcBoundary.PairedReaderState.alloc
  ```

- **PairedReaderState.raw** — The one native31 pending reset from the shared raw cache preserves reader pairing.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedRead SectorLisp.WasmBridge.RawGcBoundary.PairedReaderState.raw
  ```

- **paired_read_cost** — Every finite original ReadCost constructs an actual paired parser derivation with exact cost/events/mapped result/full heap and names. All five mutual constructors are discharged without a child IH or target derivation premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedRead SectorLisp.WasmBridge.RawGcBoundary.paired_read_cost
  ```

- **paired_read_object_cost** — Every finite original ReadObjectCost constructs the same paired parser contract, with all five mutual constructors discharged.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedRead SectorLisp.WasmBridge.RawGcBoundary.paired_read_object_cost
  ```

- **paired_read_list_cost** — Every finite original ReadListCost constructs the same paired parser contract, including both recursive children and actual paired cons allocation.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedRead SectorLisp.WasmBridge.RawGcBoundary.paired_read_list_cost
  ```

- **paired_read_value_correct** — Original finite parser cost constructs native31 with one pending reset, actual mapped return and complete paired output heap/names/raw-record state/counters/growth/ordered observations. Actual raw atomic fields derive from decoder coherence; original partial fields remain untouched. Host/scalar duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedReadValue SectorLisp.WasmBridge.RawGcBoundary.paired_read_value_correct
  ```

- **paired_apply_read_correct** — Original parser cost and selected argument fetch construct full actual Apply19 tick/dispatch/hit16/native31 and both returns, retaining mapped result, complete output heap/names/raw state/counters/growth/I/O. Original partial field inclusion, source metadata lifting and host/scalar duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedApplyRead SectorLisp.WasmBridge.RawGcBoundary.paired_apply_read_correct
  ```

## Paired original READ and source invariants

Original named READ now constructs the SAME general paired Eval contract directly, preserving the existing metadata witness and original atom-only refresh instead of equating it with every raw field. Original all18 source heap and I/O theorems discharge saved pointers, source frontiers/traces and current old-prefix closure in Evlis, both Evcon branches and complete application/ordinary callers. These results preserve both original mixed GC choices and add no GC identity-compatibility duty. Full mutual induction, scalar/peak certificate existence, arbitrary original annotation/PRINT refinement and admitted host/successfailure remain open; whole-program checkboxes stay unchecked.

- **PairedReaderState.refreshed** — Paired records derive inclusion and atom-only shape of the ORIGINAL refreshed READ fields at the common Eval boundary. The original atom-only view and actual raw decoder view remain distinct; no full field equality or future state is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedNamedRead SectorLisp.WasmBridge.RawGcBoundary.PairedReaderState.refreshed
  ```

- **paired_evaluation_named_read** — The ORIGINAL named READ cost, including its unchanged metadata boundary, constructs complete actual Apply19/native31 and the SAME general paired Eval contract. Original refreshed fields, final inclusion/atom shape, full final pairing/map/raw state/counters/growth/I/O are retained. No child IH, metadata stability or target run/state premise remains; final source heap/name and initial host/resource capacities remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedNamedRead SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_named_read
  ```

- **source_fetch_pointer_live** — Successful original fetch derives the selected pointer liveness from source heap validity without an allocated-pointer or target heap-window premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedSourceBranches SectorLisp.WasmBridge.RawGcBoundary.source_fetch_pointer_live
  ```

- **paired_evaluation_evlis_source** — Original all18 head source heap preservation and source I/O derive saved tail/head liveness, frontier growth and head trace for actual native17/alloc12. The SAME two general child IHs and source allocation capacity remain; neither original GC order is restricted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedSourceBranches SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_evlis_source
  ```

- **paired_evaluation_evcon_selected_source** — Original all18 predicate source derives old clauses, frontier and trace for selected Evcon. The SAME two general children construct actual current refetches and both caller returns; source frontier/trace premises are eliminated.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedSourceBranches SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_evcon_selected_source
  ```

- **paired_evaluation_evcon_skipped_source** — Original all18 predicate source derives old clauses, frontier and trace for skipped Evcon and recursive18 with both returns. The SAME general child contracts are retained.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedSourceBranches SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_evcon_skipped_source
  ```

- **paired_evaluation_application_source** — Both original all18 Evlis/Apply source children derive saved function liveness, both frontiers, old-prefix closure and both source traces. The SAME two general paired children construct complete native20/native16 and final pairing/maps/observations; source peak capacity remains explicit, with no GC identity compatibility duty.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedSourceBranches SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_application_source
  ```

- **paired_evaluation_ordinary_source** — Both original all18 source children construct complete Eval22/native21/application20/native16 and all returns through their SAME general paired IHs. Source liveness/frontiers/closure/traces are derived; no separate application IH or GC identity compatibility is assumed. Full final pairing/map/raw state/resources/I/O are retained; source peak remains explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedSourceOrdinary SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_ordinary_source
  ```

## Frozen original READ and mixed source invariants

The ORIGINAL frozen READ path also constructs the SAME paired Eval contract without refreshing its source map. Pure parser byte-prefix preservation gives final inclusion, and all18 original source constructors preserve the protected field domain from initialization. Separate all18 heap proofs retain the exact original frozen READ/PRINT effects and both mixed GC orders. Those source proofs discharge saved pointers/frontiers/traces/closure in original Evlis/Evcon/application/ordinary callers. Source validity/initial environment liveness, scalar/peak certificate existence, full mutual construction, arbitrary original annotation/PRINT refinement and admitted host/successfailure remain open. This preserves the full research scope and does not close whole-program checkboxes.

- **record_byte_append_before** — A fresh record at the source frontier changes no earlier byte, even if older records leave gaps.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedFrozenFields SectorLisp.WasmBridge.RawGcBoundary.record_byte_append_before
  ```

- **intern_record_prefix** — Pure source interning preserves every earlier record byte and grows the name frontier.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedFrozenFields SectorLisp.WasmBridge.RawGcBoundary.intern_record_prefix
  ```

- **read_cost_record_prefix** — All five mutual finite parser constructors preserve every byte below the entry frontier, composing nested head/tail prefixes through proved frontier growth. No target memory/run is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedFrozenFields SectorLisp.WasmBridge.RawGcBoundary.read_cost_record_prefix
  ```

- **paired_reader_frozen_fields** — Original frozen field inclusion and atom shape follow after finite READ from the protected entry domain, pure record-byte preservation and exact final paired records. The original source map is unchanged and no full raw-field equality is required.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedFrozenFields SectorLisp.WasmBridge.RawGcBoundary.paired_reader_frozen_fields
  ```

- **paired_evaluation_frozen_read** — ORIGINAL frozen NamedReadCost constructs complete actual Apply19/native31 and the SAME paired Eval contract, retaining metadata and its unchanged partial atomic map. Pure byte-prefix preservation derives final inclusion. The protected entry source domain and scalar/host capacities remain explicit; no child IH, source refresh or metadata-stability premise is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedFrozenRead SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_frozen_read
  ```

- **named_read_frozen_atomic** — Every original named finite READ preserves its frozen atomic map.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedFrozenDomain SectorLisp.WasmBridge.RawGcBoundary.named_read_frozen_atomic
  ```

- **named_print_frozen_atomic** — Every original PRINT cost preserves the frozen atomic map for every allowed alias and exact registers/events.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedFrozenDomain SectorLisp.WasmBridge.RawGcBoundary.named_print_frozen_atomic
  ```

- **named_eval_frozen_domain** — All eighteen original named source constructors preserve the protected frozen domain from its initialized entry. Finite READ/PRINT frames and source frontier extension discharge the duty while preserving both mixed GC orders and every PRINT alias. No heap-validity, source-refresh, metadata-stability or target-execution premise is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedFrozenDomain SectorLisp.WasmBridge.RawGcBoundary.named_eval_frozen_domain
  ```

- **named_evlis_frozen_domain** — All eighteen original named source constructors preserve the protected frozen domain from its initialized entry. Finite READ/PRINT frames and source frontier extension discharge the duty while preserving both mixed GC orders and every PRINT alias. No heap-validity, source-refresh, metadata-stability or target-execution premise is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedFrozenDomain SectorLisp.WasmBridge.RawGcBoundary.named_evlis_frozen_domain
  ```

- **named_evcon_frozen_domain** — All eighteen original named source constructors preserve the protected frozen domain from its initialized entry. Finite READ/PRINT frames and source frontier extension discharge the duty while preserving both mixed GC orders and every PRINT alias. No heap-validity, source-refresh, metadata-stability or target-execution premise is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedFrozenDomain SectorLisp.WasmBridge.RawGcBoundary.named_evcon_frozen_domain
  ```

- **named_apply_frozen_domain** — All eighteen original named source constructors preserve the protected frozen domain from its initialized entry. Finite READ/PRINT frames and source frontier extension discharge the duty while preserving both mixed GC orders and every PRINT alias. No heap-validity, source-refresh, metadata-stability or target-execution premise is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedFrozenDomain SectorLisp.WasmBridge.RawGcBoundary.named_apply_frozen_domain
  ```

- **eval_heap** — All eighteen ORIGINAL frozen source constructors preserve heap validity, returned-pointer liveness, the invocation frontier/old prefix and exact unchanged atomic map, for BOTH mixed GC orders. Only initialized source validity/atom shape/environment liveness are inputs; no corrected-READ source or GC identity compatibility is substituted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalMixedHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.OriginalMixedHeap.eval_heap
  ```

- **evlis_heap** — All eighteen ORIGINAL frozen source constructors preserve heap validity, returned-pointer liveness, the invocation frontier/old prefix and exact unchanged atomic map, for BOTH mixed GC orders. Only initialized source validity/atom shape/environment liveness are inputs; no corrected-READ source or GC identity compatibility is substituted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalMixedHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.OriginalMixedHeap.evlis_heap
  ```

- **evcon_heap** — All eighteen ORIGINAL frozen source constructors preserve heap validity, returned-pointer liveness, the invocation frontier/old prefix and exact unchanged atomic map, for BOTH mixed GC orders. Only initialized source validity/atom shape/environment liveness are inputs; no corrected-READ source or GC identity compatibility is substituted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalMixedHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.OriginalMixedHeap.evcon_heap
  ```

- **apply_heap** — All eighteen ORIGINAL frozen source constructors preserve heap validity, returned-pointer liveness, the invocation frontier/old prefix and exact unchanged atomic map, for BOTH mixed GC orders. Only initialized source validity/atom shape/environment liveness are inputs; no corrected-READ source or GC identity compatibility is substituted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalMixedHeapInvariant SectorLisp.WasmBridge.RepairedReader.SourceHeap.OriginalMixedHeap.apply_heap
  ```

- **paired_evaluation_evlis_frozen_source** — Original frozen all18 head source derives saved tail/head pointers, frontier and trace for full actual native17/alloc12 under the SAME two general child contracts. Allocation capacity remains explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedOriginalSourceBranches SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_evlis_frozen_source
  ```

- **paired_evaluation_evcon_selected_frozen_source** — Original frozen all18 predicate source derives saved clauses, frontier and trace for complete selected Evcon/current refetches/returns under the SAME two general child contracts.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedOriginalSourceBranches SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_evcon_selected_frozen_source
  ```

- **paired_evaluation_evcon_skipped_frozen_source** — Original frozen all18 predicate source derives saved clauses, frontier and trace for skipped Evcon/recursive18/returns under the SAME two general child contracts.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedOriginalSourceBranches SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_evcon_skipped_frozen_source
  ```

- **paired_evaluation_application_frozen_source** — Original frozen Evlis/Apply children derive saved function liveness, both frontiers/traces and current old-prefix closure, then construct full actual application20/native16/maps/returns under SAME general IHs. Source peak capacity remains explicit, with BOTH mixed source orders and no GC identity compatibility duty.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedOriginalSourceBranches SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_application_frozen_source
  ```

- **paired_evaluation_ordinary_frozen_source** — Original frozen Evlis/Apply children construct actual Eval22/native21/application20/native16 and all returns with complete final pairing/map/raw state/counters/growth/I/O. Source validity/liveness/frontier/closure/traces follow from the ORIGINAL all18 source, with BOTH mixed orders; source peak and two general child contracts remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedOriginalSourceOrdinary SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_ordinary_frozen_source
  ```

## Original recursive resource certificates and paired entry budgets

One original finite named source entry heap budget and final name ceiling now construct resource annotations at EVERY nested Eval/Evlis/Evcon/Apply node. All18 original constructors retain frozen READ, every PRINT alias and both mixed GC orders. GC scratch capacity is derived from the exact copy-count/tick equation, without car-first identity compatibility. Erasure proves the annotations imply the exact original named semantics; it does not prove arbitrary existential metadata has a coherent named annotation. The actual paired application, ordinary Eval, Evlis, anonymous Apply and frozen READ callers use the same entry budget to derive their capacity duties. Full machine mutual construction, encoding/initialized source scope, metadata coverage, PRINT refinement and admitted host success/failure remain open. The entry budget is an explicit sufficient condition; this does not assert every successful machine run satisfies it. Work aided by Muse Spark and Codex.

- **original_named_read_heap_growth** — Exact original frozen named source heap frontier is monotone and bounded by its finite cost; all18 mutual source constructors, every PRINT alias and both mixed GC orders are retained.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceHeapGrowth SectorLisp.WasmBridge.original_named_read_heap_growth
  ```

- **original_named_eval_heap_growth** — Exact original frozen named source heap frontier is monotone and bounded by its finite cost; all18 mutual source constructors, every PRINT alias and both mixed GC orders are retained.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceHeapGrowth SectorLisp.WasmBridge.original_named_eval_heap_growth
  ```

- **original_named_evlis_heap_growth** — Exact original frozen named source heap frontier is monotone and bounded by its finite cost; all18 mutual source constructors, every PRINT alias and both mixed GC orders are retained.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceHeapGrowth SectorLisp.WasmBridge.original_named_evlis_heap_growth
  ```

- **original_named_evcon_heap_growth** — Exact original frozen named source heap frontier is monotone and bounded by its finite cost; all18 mutual source constructors, every PRINT alias and both mixed GC orders are retained.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceHeapGrowth SectorLisp.WasmBridge.original_named_evcon_heap_growth
  ```

- **original_named_apply_heap_growth** — Exact original frozen named source heap frontier is monotone and bounded by its finite cost; all18 mutual source constructors, every PRINT alias and both mixed GC orders are retained.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceHeapGrowth SectorLisp.WasmBridge.original_named_apply_heap_growth
  ```

- **original_application_source_budgets** — One original source entry heap budget and final name ceiling derive child/endpoint resources, allocation and mixed-GC scratch capacity without copy-identity compatibility or future target state.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceResources SectorLisp.WasmBridge.original_application_source_budgets
  ```

- **original_eval_node_resources** — One original source entry heap budget and final name ceiling derive child/endpoint resources, allocation and mixed-GC scratch capacity without copy-identity compatibility or future target state.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceResources SectorLisp.WasmBridge.original_eval_node_resources
  ```

- **original_evlis_node_resources** — One original source entry heap budget and final name ceiling derive child/endpoint resources, allocation and mixed-GC scratch capacity without copy-identity compatibility or future target state.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceResources SectorLisp.WasmBridge.original_evlis_node_resources
  ```

- **original_evcon_node_resources** — One original source entry heap budget and final name ceiling derive child/endpoint resources, allocation and mixed-GC scratch capacity without copy-identity compatibility or future target state.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceResources SectorLisp.WasmBridge.original_evcon_node_resources
  ```

- **original_apply_node_resources** — One original source entry heap budget and final name ceiling derive child/endpoint resources, allocation and mixed-GC scratch capacity without copy-identity compatibility or future target state.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceResources SectorLisp.WasmBridge.original_apply_node_resources
  ```

- **original_evlis_cons_source_resources** — One original source entry heap budget and final name ceiling derive child/endpoint resources, allocation and mixed-GC scratch capacity without copy-identity compatibility or future target state.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceResources SectorLisp.WasmBridge.original_evlis_cons_source_resources
  ```

- **original_evcon_selected_source_resources** — One original source entry heap budget and final name ceiling derive child/endpoint resources, allocation and mixed-GC scratch capacity without copy-identity compatibility or future target state.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceResources SectorLisp.WasmBridge.original_evcon_selected_source_resources
  ```

- **original_evcon_skipped_source_resources** — One original source entry heap budget and final name ceiling derive child/endpoint resources, allocation and mixed-GC scratch capacity without copy-identity compatibility or future target state.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceResources SectorLisp.WasmBridge.original_evcon_skipped_source_resources
  ```

- **original_anonymous_apply_source_resources** — One original source entry heap budget and final name ceiling derive child/endpoint resources, allocation and mixed-GC scratch capacity without copy-identity compatibility or future target state.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceResources SectorLisp.WasmBridge.original_anonymous_apply_source_resources
  ```

- **original_application_child_source_resources** — One original source entry heap budget and final name ceiling derive child/endpoint resources, allocation and mixed-GC scratch capacity without copy-identity compatibility or future target state.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceResources SectorLisp.WasmBridge.original_application_child_source_resources
  ```

- **original_application_core_source_budgets** — One original source entry heap budget and final name ceiling derive child/endpoint resources, allocation and mixed-GC scratch capacity without copy-identity compatibility or future target state.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalSourceResources SectorLisp.WasmBridge.original_application_core_source_budgets
  ```

- **original_eval_resource_certificate** — Construct every recursive original resource annotation from the exact original named cost and one entry heap/name budget. All18 branches retain frozen READ, all PRINT aliases and both GC orders. Encoding, metadata annotation completeness and machine/initialized host execution remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalResourceCertificates SectorLisp.WasmBridge.original_eval_resource_certificate
  ```

- **original_evlis_resource_certificate** — Construct every recursive original resource annotation from the exact original named cost and one entry heap/name budget. All18 branches retain frozen READ, all PRINT aliases and both GC orders. Encoding, metadata annotation completeness and machine/initialized host execution remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalResourceCertificates SectorLisp.WasmBridge.original_evlis_resource_certificate
  ```

- **original_evcon_resource_certificate** — Construct every recursive original resource annotation from the exact original named cost and one entry heap/name budget. All18 branches retain frozen READ, all PRINT aliases and both GC orders. Encoding, metadata annotation completeness and machine/initialized host execution remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalResourceCertificates SectorLisp.WasmBridge.original_evcon_resource_certificate
  ```

- **original_apply_resource_certificate** — Construct every recursive original resource annotation from the exact original named cost and one entry heap/name budget. All18 branches retain frozen READ, all PRINT aliases and both GC orders. Encoding, metadata annotation completeness and machine/initialized host execution remain separate.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalResourceCertificates SectorLisp.WasmBridge.original_apply_resource_certificate
  ```

- **original_resource_eval_cost_erases** — Erase original resource annotations to the exact named/original source semantics or expose final capacities, without selecting a GC order or PRINT alias. This resource certificate does not assert actual machine execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalResourceProperties SectorLisp.WasmBridge.original_resource_eval_cost_erases
  ```

- **original_resource_eval_resources** — Erase original resource annotations to the exact named/original source semantics or expose final capacities, without selecting a GC order or PRINT alias. This resource certificate does not assert actual machine execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalResourceProperties SectorLisp.WasmBridge.original_resource_eval_resources
  ```

- **original_resource_eval_original** — Erase original resource annotations to the exact named/original source semantics or expose final capacities, without selecting a GC order or PRINT alias. This resource certificate does not assert actual machine execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalResourceProperties SectorLisp.WasmBridge.original_resource_eval_original
  ```

- **original_resource_evlis_cost_erases** — Erase original resource annotations to the exact named/original source semantics or expose final capacities, without selecting a GC order or PRINT alias. This resource certificate does not assert actual machine execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalResourceProperties SectorLisp.WasmBridge.original_resource_evlis_cost_erases
  ```

- **original_resource_evlis_resources** — Erase original resource annotations to the exact named/original source semantics or expose final capacities, without selecting a GC order or PRINT alias. This resource certificate does not assert actual machine execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalResourceProperties SectorLisp.WasmBridge.original_resource_evlis_resources
  ```

- **original_resource_evlis_original** — Erase original resource annotations to the exact named/original source semantics or expose final capacities, without selecting a GC order or PRINT alias. This resource certificate does not assert actual machine execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalResourceProperties SectorLisp.WasmBridge.original_resource_evlis_original
  ```

- **original_resource_evcon_cost_erases** — Erase original resource annotations to the exact named/original source semantics or expose final capacities, without selecting a GC order or PRINT alias. This resource certificate does not assert actual machine execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalResourceProperties SectorLisp.WasmBridge.original_resource_evcon_cost_erases
  ```

- **original_resource_evcon_resources** — Erase original resource annotations to the exact named/original source semantics or expose final capacities, without selecting a GC order or PRINT alias. This resource certificate does not assert actual machine execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalResourceProperties SectorLisp.WasmBridge.original_resource_evcon_resources
  ```

- **original_resource_evcon_original** — Erase original resource annotations to the exact named/original source semantics or expose final capacities, without selecting a GC order or PRINT alias. This resource certificate does not assert actual machine execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalResourceProperties SectorLisp.WasmBridge.original_resource_evcon_original
  ```

- **original_resource_apply_cost_erases** — Erase original resource annotations to the exact named/original source semantics or expose final capacities, without selecting a GC order or PRINT alias. This resource certificate does not assert actual machine execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalResourceProperties SectorLisp.WasmBridge.original_resource_apply_cost_erases
  ```

- **original_resource_apply_resources** — Erase original resource annotations to the exact named/original source semantics or expose final capacities, without selecting a GC order or PRINT alias. This resource certificate does not assert actual machine execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalResourceProperties SectorLisp.WasmBridge.original_resource_apply_resources
  ```

- **original_resource_apply_original** — Erase original resource annotations to the exact named/original source semantics or expose final capacities, without selecting a GC order or PRINT alias. This resource certificate does not assert actual machine execution.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedOriginalResourceProperties SectorLisp.WasmBridge.original_resource_apply_original
  ```

- **paired_evaluation_application_original_budget** — One original source entry budget derives allocation or GC scratch capacity for the full actual paired caller, retaining complete final heap/map/raw state/counters/growth/I/O and the same general child contracts. Frozen READ protected domain, source validity/environment encoding and final name bounds remain explicit where needed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedOriginalBudget SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_application_original_budget
  ```

- **paired_evaluation_ordinary_original_budget** — One original source entry budget derives allocation or GC scratch capacity for the full actual paired caller, retaining complete final heap/map/raw state/counters/growth/I/O and the same general child contracts. Frozen READ protected domain, source validity/environment encoding and final name bounds remain explicit where needed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedOriginalBudget SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_ordinary_original_budget
  ```

- **paired_evaluation_evlis_original_budget** — One original source entry budget derives allocation or GC scratch capacity for the full actual paired caller, retaining complete final heap/map/raw state/counters/growth/I/O and the same general child contracts. Frozen READ protected domain, source validity/environment encoding and final name bounds remain explicit where needed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedOriginalBudget SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_evlis_original_budget
  ```

- **paired_evaluation_anonymous_original_budget** — One original source entry budget derives allocation or GC scratch capacity for the full actual paired caller, retaining complete final heap/map/raw state/counters/growth/I/O and the same general child contracts. Frozen READ protected domain, source validity/environment encoding and final name bounds remain explicit where needed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedOriginalBudget SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_anonymous_original_budget
  ```

- **paired_evaluation_frozen_read_original_budget** — One original source entry budget derives allocation or GC scratch capacity for the full actual paired caller, retaining complete final heap/map/raw state/counters/growth/I/O and the same general child contracts. Frozen READ protected domain, source validity/environment encoding and final name bounds remain explicit where needed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedOriginalBudget SectorLisp.WasmBridge.RawGcBoundary.paired_evaluation_frozen_read_original_budget
  ```

## Exact fuel and Evlis failure after completed heads

The actual Evlis17 caller now constructs a successful head, prepares its saved tail arguments and reaches the tail17 tick abort4 at exact fuel. The failure retains the head-return store, memory, full source/actual heap map, raw globals, prior ordered I/O and the suspended native/local/label/allocation continuation; no synthetic normal resumption or future failed-execution oracle is assumed. The old successful contract reserves the entire input queue and only permits empty input at exact exhaustion. A separate exact-cost contract keeps the SAME raw/host/capacity premises while charging cost≤fuel. Genuine original NIL, QUOTE and finite symbol heads construct this stronger contract and the complete failure path with remaining input allowed. QUOTE retains its actual dynamic global11 write. Generic head composition still needs its uniform precise child proof; precise READ, other recursive heads, accumulated host failures and whole-interpreter failure remain open. No whole-program checkbox is closed. Work aided by Muse Spark and Codex.

- **ticked_zero_abort** — Derive the actual abort4/code1/detail0 path from the returned zero-fuel store and exact native/import bindings, or audit the older successful contract that reserves remaining input and therefore requires empty input at exact exhaustion.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedEvaluatorZeroAbort SectorLisp.WasmBridge.RepairedReader.EvaluatorState.ticked_zero_abort
  ```

- **evlis_zero_abort** — Derive the actual abort4/code1/detail0 path from the returned zero-fuel store and exact native/import bindings, or audit the older successful contract that reserves remaining input and therefore requires empty input at exact exhaustion.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedEvaluatorZeroAbort SectorLisp.WasmBridge.RepairedReader.EvaluatorState.evlis_zero_abort
  ```

- **eval_zero_abort** — Derive the actual abort4/code1/detail0 path from the returned zero-fuel store and exact native/import bindings, or audit the older successful contract that reserves remaining input and therefore requires empty input at exact exhaustion.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedEvaluatorZeroAbort SectorLisp.WasmBridge.RepairedReader.EvaluatorState.eval_zero_abort
  ```

- **exact_budget_empty** — Derive the actual abort4/code1/detail0 path from the returned zero-fuel store and exact native/import bindings, or audit the older successful contract that reserves remaining input and therefore requires empty input at exact exhaustion.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedEvaluatorZeroAbort SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationInputs.exact_budget_empty
  ```

- **paired_evlis_head_zero_abort** — Construct real Evlis entry, completed paired head, saved tail arguments and tail17 zero-fuel abort. Preserve full source/actual pairing/map/raw state and earlier I/O with suspended native/label/local/allocation continuation. The older head contract requires empty input at exact exhaustion; general READ-input prefixes are not claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvlisFailure SectorLisp.WasmBridge.RawGcBoundary.paired_evlis_head_zero_abort
  ```

- **paired_evlis_nil_head_zero_abort** — Construct real Evlis entry, completed paired head, saved tail arguments and tail17 zero-fuel abort. Preserve full source/actual pairing/map/raw state and earlier I/O with suspended native/label/local/allocation continuation. The older head contract requires empty input at exact exhaustion; general READ-input prefixes are not claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvlisFailure SectorLisp.WasmBridge.RawGcBoundary.paired_evlis_nil_head_zero_abort
  ```

- **paired_evlis_quote_head_zero_abort** — Construct real Evlis entry, completed paired head, saved tail arguments and tail17 zero-fuel abort. Preserve full source/actual pairing/map/raw state and earlier I/O with suspended native/label/local/allocation continuation. The older head contract requires empty input at exact exhaustion; general READ-input prefixes are not claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvlisFailure SectorLisp.WasmBridge.RawGcBoundary.paired_evlis_quote_head_zero_abort
  ```

- **exact** — Preserve the same raw/host/heap/name capacities with exact cost≤fuel rather than charging remaining input; derive it from the conservative contract and transport it through a completed silent prefix. No actual execution is an input field.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedExactEvaluationInputs SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationInputs.exact
  ```

- **afterSilent** — Preserve the same raw/host/heap/name capacities with exact cost≤fuel rather than charging remaining input; derive it from the conservative contract and transport it through a completed silent prefix. No actual execution is an input field.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedExactEvaluationInputs SectorLisp.WasmBridge.RepairedReader.RawRecordExactEvaluationInputs.afterSilent
  ```

- **paired_precise_eval_nil** — Construct full actual original NIL/QUOTE/finite symbol lookup under exact-cost inputs, retaining full heap pairing/map/state/counters/ordered observations and arbitrary remaining input. No recursive IH or future target run is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedExactBase SectorLisp.WasmBridge.RawGcBoundary.paired_precise_eval_nil
  ```

- **paired_precise_eval_quote** — Construct full actual original NIL/QUOTE/finite symbol lookup under exact-cost inputs, retaining full heap pairing/map/state/counters/ordered observations and arbitrary remaining input. No recursive IH or future target run is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedExactBase SectorLisp.WasmBridge.RawGcBoundary.paired_precise_eval_quote
  ```

- **paired_precise_eval_symbol** — Construct full actual original NIL/QUOTE/finite symbol lookup under exact-cost inputs, retaining full heap pairing/map/state/counters/ordered observations and arbitrary remaining input. No recursive IH or future target run is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedExactBase SectorLisp.WasmBridge.RawGcBoundary.paired_precise_eval_symbol
  ```

- **paired_precise_evlis_head_zero_abort** — Construct complete Evlis17 head→saved-tail→abort4 from precise paired head execution, including genuine original NIL/QUOTE/finite symbol lookup cases without a child IH. Remaining input is allowed; full raw returned state, source/actual pairing/map, earlier I/O and suspended actual continuation survive. Precise READ, other recursive heads and whole-interpreter failure remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseEvlisFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_head_zero_abort
  ```

- **paired_precise_evlis_nil_head_zero_abort** — Construct complete Evlis17 head→saved-tail→abort4 from precise paired head execution, including genuine original NIL/QUOTE/finite symbol lookup cases without a child IH. Remaining input is allowed; full raw returned state, source/actual pairing/map, earlier I/O and suspended actual continuation survive. Precise READ, other recursive heads and whole-interpreter failure remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseEvlisFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_nil_head_zero_abort
  ```

- **paired_precise_evlis_quote_head_zero_abort** — Construct complete Evlis17 head→saved-tail→abort4 from precise paired head execution, including genuine original NIL/QUOTE/finite symbol lookup cases without a child IH. Remaining input is allowed; full raw returned state, source/actual pairing/map, earlier I/O and suspended actual continuation survive. Precise READ, other recursive heads and whole-interpreter failure remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseEvlisFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_quote_head_zero_abort
  ```

- **paired_precise_evlis_symbol_head_zero_abort** — Construct complete Evlis17 head→saved-tail→abort4 from precise paired head execution, including genuine original NIL/QUOTE/finite symbol lookup cases without a child IH. Remaining input is allowed; full raw returned state, source/actual pairing/map, earlier I/O and suspended actual continuation survive. Precise READ, other recursive heads and whole-interpreter failure remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseEvlisFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_symbol_head_zero_abort
  ```

## Exact-cost original READ and complete paired callers

The full original finite READ cost now suffices without charging the unconsumed input queue as extra fuel. All five parser constructors, the actual native31 pending reset and complete Apply19 caller returns are constructed. Original frozen and atom-only refreshed metadata are bridged separately to the same precise full paired result. Source/host/physical capacities and the protected frozen field domain remain explicit. This does not complete original metadata annotation, all18 evaluator induction, PRINT alias correspondence, other recursive/import failures or same-binary initialization/admitted host correctness. These proofs were aided by Muse Spark and Codex.

- **precise_scan_correct** — Construct complete original finite scanToken/native26 execution with result.consumed≤fuel; retain the entire remaining input queue, exact raw cache/pending/counters/store/memory and ordered echo/events. Token-capacity and host bounds remain explicit; no child-run oracle.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ColdScanPreciseCost SectorLisp.WasmBridge.ColdScanner.precise_scan_correct
  ```

- **precise_scan_refines** — Construct complete original finite scanToken/native26 execution with result.consumed≤fuel; retain the entire remaining input queue, exact raw cache/pending/counters/store/memory and ordered echo/events. Token-capacity and host bounds remain explicit; no child-run oracle.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ColdScanPreciseRefinement SectorLisp.WasmBridge.ColdScanner.precise_scan_refines
  ```

- **read_scan_precise_refines** — Lift exact consumed-prefix scanner execution to complete original reader state, names, heap/page representation and ordered I/O; unread input is retained.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadScannerPrecise SectorLisp.WasmBridge.RepairedReader.read_scan_precise_refines
  ```

- **read_precise_list_scan_prefix** — Construct the actual list30 entry/scanner/saved-local/close-or-cons continuation using consumed+1 fuel, retaining complete reader state/memory and ordered source observations; no child execution is supplied.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseListPrefix SectorLisp.WasmBridge.RepairedReader.read_precise_list_scan_prefix
  ```

- **read_precise_list_nil_correct** — Construct the actual list30 entry/scanner/saved-local/close-or-cons continuation using consumed+1 fuel, retaining complete reader state/memory and ordered source observations; no child execution is supplied.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseListNil SectorLisp.WasmBridge.RepairedReader.read_precise_list_nil_correct
  ```

- **read_precise_list_cons_prefix** — Construct the actual list30 entry/scanner/saved-local/close-or-cons continuation using consumed+1 fuel, retaining complete reader state/memory and ordered source observations; no child execution is supplied.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseListConsPrefix SectorLisp.WasmBridge.RepairedReader.read_precise_list_cons_prefix
  ```

- **scanLayout** — Construct the corresponding original atomic/opening/NIL/cons source rule under exact-cost inputs, including actual native calls and full ReaderResult state/memory/frames/I/O. Opening/cons composition helpers consume uniform child hypotheses, discharged by the final mutual induction.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseSimulation SectorLisp.WasmBridge.RepairedReader.PreciseReaderInputs.scanLayout
  ```

- **read_precise_atom_simulation** — Construct the corresponding original atomic/opening/NIL/cons source rule under exact-cost inputs, including actual native calls and full ReaderResult state/memory/frames/I/O. Opening/cons composition helpers consume uniform child hypotheses, discharged by the final mutual induction.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseAtomSimulation SectorLisp.WasmBridge.RepairedReader.read_precise_atom_simulation
  ```

- **read_precise_nil_simulation** — Construct the corresponding original atomic/opening/NIL/cons source rule under exact-cost inputs, including actual native calls and full ReaderResult state/memory/frames/I/O. Opening/cons composition helpers consume uniform child hypotheses, discharged by the final mutual induction.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseNilSimulation SectorLisp.WasmBridge.RepairedReader.read_precise_nil_simulation
  ```

- **read_precise_opening_simulation** — Construct the corresponding original atomic/opening/NIL/cons source rule under exact-cost inputs, including actual native calls and full ReaderResult state/memory/frames/I/O. Opening/cons composition helpers consume uniform child hypotheses, discharged by the final mutual induction.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseOpeningSimulation SectorLisp.WasmBridge.RepairedReader.read_precise_opening_simulation
  ```

- **afterPrefix** — Derive each recursive child exact fuel/capacity/input/host contract from the actual completed prefix and original source effects, preserving remaining input and earlier I/O; no future state/run is supplied.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseChildResources SectorLisp.WasmBridge.RepairedReader.PreciseReaderInputs.afterPrefix
  ```

- **read_precise_cons_simulation** — Construct the corresponding original atomic/opening/NIL/cons source rule under exact-cost inputs, including actual native calls and full ReaderResult state/memory/frames/I/O. Opening/cons composition helpers consume uniform child hypotheses, discharged by the final mutual induction.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseConsSimulation SectorLisp.WasmBridge.RepairedReader.read_precise_cons_simulation
  ```

- **read_precise_object_cost_simulation** — Mutual induction over all five original Read/Object/List constructors constructs every actual recursive object29/list30 call under the precise shared contract. No recursive child-run/IH is a premise of the final theorem; exact cost, full state/heap/names/frames and ordered I/O are retained.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseMutualCorrect SectorLisp.WasmBridge.RepairedReader.read_precise_object_cost_simulation
  ```

- **read_precise_list_cost_simulation** — Mutual induction over all five original Read/Object/List constructors constructs every actual recursive object29/list30 call under the precise shared contract. No recursive child-run/IH is a premise of the final theorem; exact cost, full state/heap/names/frames and ordered I/O are retained.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseMutualCorrect SectorLisp.WasmBridge.RepairedReader.read_precise_list_cost_simulation
  ```

- **read_precise_object_simulation** — Mutual induction over all five original Read/Object/List constructors constructs every actual recursive object29/list30 call under the precise shared contract. No recursive child-run/IH is a premise of the final theorem; exact cost, full state/heap/names/frames and ordered I/O are retained.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseMutualCorrect SectorLisp.WasmBridge.RepairedReader.read_precise_object_simulation
  ```

- **read_precise_list_simulation** — Mutual induction over all five original Read/Object/List constructors constructs every actual recursive object29/list30 call under the precise shared contract. No recursive child-run/IH is a premise of the final theorem; exact cost, full state/heap/names/frames and ordered I/O are retained.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseMutualCorrect SectorLisp.WasmBridge.RepairedReader.read_precise_list_simulation
  ```

- **read_precise_value_cost_simulation** — Construct complete actual read_value31 or its body from all original finite READ cost derivations, including the real pending reset, every mutually recursive child and caller return. PreciseReaderInputs requires cost≤fuel and retains unused input; full reader state/memory/frames and ordered I/O survive.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseValueCorrect SectorLisp.WasmBridge.RepairedReader.read_precise_value_cost_simulation
  ```

- **read_precise_value_simulation** — Construct complete actual read_value31 or its body from all original finite READ cost derivations, including the real pending reset, every mutually recursive child and caller return. PreciseReaderInputs requires cost≤fuel and retains unused input; full reader state/memory/frames and ordered I/O survive.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseValueCorrect SectorLisp.WasmBridge.RepairedReader.read_precise_value_simulation
  ```

- **read_precise_value_body_cost_simulation** — Construct complete actual read_value31 or its body from all original finite READ cost derivations, including the real pending reset, every mutually recursive child and caller return. PreciseReaderInputs requires cost≤fuel and retains unused input; full reader state/memory/frames and ordered I/O survive.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseValueResetCorrect SectorLisp.WasmBridge.RepairedReader.read_precise_value_body_cost_simulation
  ```

- **afterPendingReset** — Construct complete actual read_value31 or its body from all original finite READ cost derivations, including the real pending reset, every mutually recursive child and caller return. PreciseReaderInputs requires cost≤fuel and retains unused input; full reader state/memory/frames and ordered I/O survive.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseValueResetCorrect SectorLisp.WasmBridge.RepairedReader.PreciseReaderInputs.afterPendingReset
  ```

- **read_precise_value_reset_cost_simulation** — Construct complete actual read_value31 or its body from all original finite READ cost derivations, including the real pending reset, every mutually recursive child and caller return. PreciseReaderInputs requires cost≤fuel and retains unused input; full reader state/memory/frames and ordered I/O survive.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseValueResetCorrect SectorLisp.WasmBridge.RepairedReader.read_precise_value_reset_cost_simulation
  ```

- **read_precise_value_reset_simulation** — Construct complete actual read_value31 or its body from all original finite READ cost derivations, including the real pending reset, every mutually recursive child and caller return. PreciseReaderInputs requires cost≤fuel and retains unused input; full reader state/memory/frames and ordered I/O survive.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseValueResetCorrect SectorLisp.WasmBridge.RepairedReader.read_precise_value_reset_simulation
  ```

- **cellEncoding** — Derive original source heap validity, pointer encoding and unchanged atomic-field map from initial reader/evaluator representation and source capacity; lift actual reader output to allocated-cell memory. No future machine execution is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseSourceResources SectorLisp.WasmBridge.RepairedReader.PreciseReaderInputs.cellEncoding
  ```

- **resetSourceResult** — Derive original source heap validity, pointer encoding and unchanged atomic-field map from initial reader/evaluator representation and source capacity; lift actual reader output to allocated-cell memory. No future machine execution is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseSourceResources SectorLisp.WasmBridge.RepairedReader.PreciseReaderInputs.resetSourceResult
  ```

- **afterReadHeap** — Derive original source heap validity, pointer encoding and unchanged atomic-field map from initial reader/evaluator representation and source capacity; lift actual reader output to allocated-cell memory. No future machine execution is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedReadPreciseHeapMemory SectorLisp.WasmBridge.RepairedReader.PreciseReaderInputs.afterReadHeap
  ```

- **raw_precise_read_value_correct** — Construct complete native31/Apply19 READ with one actual pending reset, all parser children, actual caller returns, decoder-coherent fields and full raw-record state/counters/growth/I/O. Only exact finite source cost is charged as fuel; capacities and host bounds remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPreciseReadValue SectorLisp.WasmBridge.RepairedReader.raw_precise_read_value_correct
  ```

- **raw_precise_read_fields_value_correct** — Construct complete native31/Apply19 READ with one actual pending reset, all parser children, actual caller returns, decoder-coherent fields and full raw-record state/counters/growth/I/O. Only exact finite source cost is charged as fuel; capacities and host bounds remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPreciseApplyRead SectorLisp.WasmBridge.RepairedReader.raw_precise_read_fields_value_correct
  ```

- **raw_precise_apply_read_correct** — Construct complete native31/Apply19 READ with one actual pending reset, all parser children, actual caller returns, decoder-coherent fields and full raw-record state/counters/growth/I/O. Only exact finite source cost is charged as fuel; capacities and host bounds remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPreciseApplyRead SectorLisp.WasmBridge.RepairedReader.raw_precise_apply_read_correct
  ```

- **paired_precise_read_value_correct** — Transport all five original parser cost constructors over full paired heaps/names and construct complete native31 or Apply19 with exact cost, mapped result, full raw-record state, counters, memory growth and ordered observations. Input remains arbitrary within explicit representation/capacity/host bounds; no target parser/child execution oracle.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseReadValue SectorLisp.WasmBridge.RawGcBoundary.paired_precise_read_value_correct
  ```

- **paired_precise_apply_read_correct** — Transport all five original parser cost constructors over full paired heaps/names and construct complete native31 or Apply19 with exact cost, mapped result, full raw-record state, counters, memory growth and ordered observations. Input remains arbitrary within explicit representation/capacity/host bounds; no target parser/child execution oracle.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseApplyRead SectorLisp.WasmBridge.RawGcBoundary.paired_precise_apply_read_correct
  ```

- **paired_precise_evaluation_named_read** — Construct full actual Apply19/native31 and the same precise paired Eval result for original refreshed named READ, retaining its metadata witness and distinct source atomic/raw decoder views. Cost+1 fuel suffices with unread input. Metadata annotation completeness and full all18 integration remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseNamedRead SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_named_read
  ```

- **paired_precise_evaluation_frozen_read** — Construct full actual Apply19/native31 and the same precise paired Eval result for original frozen named READ, retaining unchanged source atomic fields, metadata and protected entry domain. Cost+1 fuel suffices with unread input; original source byte-prefix facts derive inclusion. Metadata annotation completeness and full all18 integration remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseFrozenRead SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_frozen_read
  ```

## Exact-cost original recursive evaluator and collector

Original recursive evaluator callers now share the exact-cost input contract used by READ. Original finite source children derive liveness, frontier, closure and trace duties; one sufficient source entry budget supplies collector/allocation capacities. Actual mixed collection retains the saved parent map, full heap/state and ordered observations. Actual collect16 first saves the frontier and then copy15 reaches the zero-fuel tick abort, retaining its pending GC continuation. These proofs were aided by Muse Spark and Codex.

The final all18 mutual induction has not yet discharged every child hypothesis. Initial pointer/atomic encoding, named metadata, protected READ domain, source/physical/host bounds remain explicit. Original PRINT aliases, both source GC orders and frozen/refreshed READ remain distinct. READ-before-collector failure composition, initialized/admitted host correctness and the whole interpreter remain open.

- **tracePrefix** — Derive exact-cost recursive inputs from the actual completed source/machine prefix, preserving unread input, ordered host effects, returned raw state and remaining fuel. Initial representation/capacity duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedExactEvaluationPrefix SectorLisp.WasmBridge.RepairedReader.RawRecordExactEvaluationInputs.tracePrefix
  ```

- **afterPrefix** — Derive exact-cost recursive inputs from the actual completed source/machine prefix, preserving unread input, ordered host effects, returned raw state and remaining fuel. Initial representation/capacity duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedExactEvaluationPrefix SectorLisp.WasmBridge.RepairedReader.RawRecordExactEvaluationInputs.afterPrefix
  ```

- **paired_precise_evaluation_ordinary** — Construct complete ordinary Eval22/native21/global11/application20/native16 and actual returns with uniform precise Evlis/Apply children, full final paired state/maps/counters/ordered I/O. Initial source frontier/closure/trace/capacity duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseOrdinary SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_ordinary
  ```

- **paired_precise_evaluation_evlis_cons** — Construct full Evlis17 cons from SAME precise Eval22 head and Evlis17 tail, real alloc12 and returns, full pair/maps/raw state/counters/ordered observations. Original pointer/frontier/trace/allocation capacity duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseEvlis SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_evlis_cons
  ```

- **afterHit** — Transport exact-cost inputs through the real silent dispatch hit, preserving complete returned state, memory and host resources.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedExactEvaluationHit SectorLisp.WasmBridge.RepairedReader.RawRecordExactEvaluationInputs.afterHit
  ```

- **collectorInitial** — Derive the actual copy runtime state from the same current exact evaluator state and explicit representation/capacity bounds; no future copy run or unread-input fuel reserve.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPreciseCollectorInitial SectorLisp.WasmBridge.RepairedReader.RawRecordExactEvaluationInputs.collectorInitial
  ```

- **raw_precise_finite_collect_simulation** — Construct complete native16 from the finite source copy and its exact tick cost, preserving root encoding, full raw state, memory and ordered I/O. Initial pointer encoding and physical bounds remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPreciseFiniteCollectorSimulation SectorLisp.WasmBridge.RepairedReader.raw_precise_finite_collect_simulation
  ```

- **raw_precise_paired_collect_saved** — Transport each original finite mixed collection through real car-first native copying with the parent saved map, complete heap/root correspondence, raw state and observations. Both original source GC orders remain allowed; cut/closure/peak/encoding duties are explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPreciseSavedCollector SectorLisp.WasmBridge.RawGcBoundary.raw_precise_paired_collect_saved
  ```

- **paired_precise_collection_result** — Construct the full same PairedEvaluationResult and original saved parent map from original finite collection and exact-cost inputs; representation/closure/peak duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseCollectionResult SectorLisp.WasmBridge.RawGcBoundary.paired_precise_collection_result
  ```

- **paired_precise_evaluation_resolve** — Construct complete actual Apply19 resolution from original finite lookup and a child under the SAME precise paired contract, retaining all returns, final pairing/maps/state/counters/I/O.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseResolve SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_resolve
  ```

- **paired_precise_evaluation_evcon_predicate** — Construct the real guardless Evcon18 entry and predicate child under the SAME precise paired contract, with current source refetch, actual returned prefix resources and saved/current maps.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseEvcon SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_evcon_predicate
  ```

- **paired_precise_evaluation_evcon_selected** — Construct selected/skipped Evcon18 continuations using SAME precise children, original current source fetches, actual dispatch hits, labels and returns, and full final state/maps/ordered observations.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseEvconCases SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_evcon_selected
  ```

- **paired_precise_evaluation_evcon_skipped** — Construct selected/skipped Evcon18 continuations using SAME precise children, original current source fetches, actual dispatch hits, labels and returns, and full final state/maps/ordered observations.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseEvconCases SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_evcon_skipped
  ```

- **paired_precise_evaluation_conditional** — Construct complete Eval22/native21 COND18 dispatch and returns with the SAME precise Evcon child, full final pairing/maps/raw state/counters/ordered observations.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseConditional SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_conditional
  ```

- **paired_precise_evaluation_application** — Construct complete application20 Evlis17/Apply19/native16 and all caller returns using SAME precise children, exact counters/I/O and original saved map. Original frontier/closure/peak/trace bounds remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseApplication SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_application
  ```

- **paired_precise_evaluation_anonymous** — Transport original finite Pairlis through real binding allocations and current source refetch, then construct full anonymous Apply19 with the SAME precise Eval22 child and all returns. Binding capacity and initial representation duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseAnonymous SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_anonymous
  ```

- **paired_precise_evaluation_evlis_frozen_source** — Derive saved liveness, frontiers, current old closure and source traces from original finite all18 source children, then construct the corresponding precise callers. Source validity/encoding and SAME precise child hypotheses remain explicit; no replacement of frozen READ, PRINT aliases or either GC order.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseOriginalSourceBranches SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_evlis_frozen_source
  ```

- **paired_precise_evaluation_evcon_selected_frozen_source** — Derive saved liveness, frontiers, current old closure and source traces from original finite all18 source children, then construct the corresponding precise callers. Source validity/encoding and SAME precise child hypotheses remain explicit; no replacement of frozen READ, PRINT aliases or either GC order.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseOriginalSourceBranches SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_evcon_selected_frozen_source
  ```

- **paired_precise_evaluation_evcon_skipped_frozen_source** — Derive saved liveness, frontiers, current old closure and source traces from original finite all18 source children, then construct the corresponding precise callers. Source validity/encoding and SAME precise child hypotheses remain explicit; no replacement of frozen READ, PRINT aliases or either GC order.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseOriginalSourceBranches SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_evcon_skipped_frozen_source
  ```

- **paired_precise_evaluation_application_frozen_source** — Derive saved liveness, frontiers, current old closure and source traces from original finite all18 source children, then construct the corresponding precise callers. Source validity/encoding and SAME precise child hypotheses remain explicit; no replacement of frozen READ, PRINT aliases or either GC order.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseOriginalSourceBranches SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_application_frozen_source
  ```

- **paired_precise_evaluation_ordinary_frozen_source** — Derive source boundary duties from original Evlis/Apply children and construct complete ordinary Eval22/native21/application20/native16 under the SAME precise child contract; no separate application induction hypothesis.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseOriginalSourceOrdinary SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_ordinary_frozen_source
  ```

- **paired_precise_evaluation_application_original_budget** — Derive GC scratch/final allocation/binding capacity from one sufficient original source entry budget for application, ordinary Eval, Evlis, anonymous Apply and original frozen READ. Initial encoding/name/domain/resource and appropriate precise child duties remain explicit; this sufficient budget is not claimed for every native success.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseOriginalBudget SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_application_original_budget
  ```

- **paired_precise_evaluation_ordinary_original_budget** — Derive GC scratch/final allocation/binding capacity from one sufficient original source entry budget for application, ordinary Eval, Evlis, anonymous Apply and original frozen READ. Initial encoding/name/domain/resource and appropriate precise child duties remain explicit; this sufficient budget is not claimed for every native success.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseOriginalBudget SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_ordinary_original_budget
  ```

- **paired_precise_evaluation_evlis_original_budget** — Derive GC scratch/final allocation/binding capacity from one sufficient original source entry budget for application, ordinary Eval, Evlis, anonymous Apply and original frozen READ. Initial encoding/name/domain/resource and appropriate precise child duties remain explicit; this sufficient budget is not claimed for every native success.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseOriginalBudget SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_evlis_original_budget
  ```

- **paired_precise_evaluation_anonymous_original_budget** — Derive GC scratch/final allocation/binding capacity from one sufficient original source entry budget for application, ordinary Eval, Evlis, anonymous Apply and original frozen READ. Initial encoding/name/domain/resource and appropriate precise child duties remain explicit; this sufficient budget is not claimed for every native success.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseOriginalBudget SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_anonymous_original_budget
  ```

- **paired_precise_evaluation_frozen_read_original_budget** — Derive GC scratch/final allocation/binding capacity from one sufficient original source entry budget for application, ordinary Eval, Evlis, anonymous Apply and original frozen READ. Initial encoding/name/domain/resource and appropriate precise child duties remain explicit; this sufficient budget is not claimed for every native success.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseOriginalBudget SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_frozen_read_original_budget
  ```

- **collect_zero_abort** — Construct actual collect16 entry/frontier save and copy15 zero-fuel tick abort4 from the SAME returned zero-fuel evaluator state. Retain real collector/copy frames and unexecuted GC continuation; no future failure/copy execution premise. READ-before-collector composition remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedCollectorZeroAbort SectorLisp.WasmBridge.RepairedReader.EvaluatorState.collect_zero_abort
  ```

## Original READ before actual collector failure

An actual application20 prefix now returns its original READ result before collect16 saves the frontier and copy15 reaches the zero-fuel tick abort4. The NIL-Evlis specialization constructs both successful children without a child IH, including every original finite READ parser branch. Full returned heap/names/maps/raw counters/memory, remaining input and earlier ordered I/O survive in the real suspended continuation; abort cannot resume. These proofs were aided by Muse Spark and Codex.

Original initial representation/protected fields, NIL argument fetch and host/physical capacities remain explicit. This is not a same-binary initialized reachability theorem, nor a complete all18 mutual/success/failure certificate. Original PRINT correspondence and metadata completeness remain open.

- **paired_precise_evlis_nil** — Construct the actual native17 NIL branch and return with exact one-tick fuel, arbitrary remaining input, full paired state/raw globals/ordered observations and no child IH.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseApplicationAbort SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_nil
  ```

- **paired_precise_application_collector_zero_abort** — Construct actual application20 Evlis17 and Apply19 returns under the SAME precise successful child contract, then derive collect16 frontier-save/copy15 tick/abort4 from the returned fuel0 state. Full source/actual heaps/names/map/raw counters/memory and earlier I/O survive; exact pending continuation and no resumption are proved. Initial representation, first source trace/frontier and successful child hypotheses remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseApplicationAbort SectorLisp.WasmBridge.RawGcBoundary.paired_precise_application_collector_zero_abort
  ```

- **paired_precise_original_read_collector_zero_abort** — The original frozen NamedReadCost derives all actual Apply19/native31 parser children and returns without a READ child IH or target parser/run oracle, followed by real application20/collect16/copy15 zero-fuel abort. Returned READ heap/names/remaining input/ordered I/O and saved parent map survive. First Evlis child and original protected initial representation remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseApplicationAbort SectorLisp.WasmBridge.RawGcBoundary.paired_precise_original_read_collector_zero_abort
  ```

- **paired_precise_original_read_nil_collector_zero_abort** — Construct actual NIL Evlis17 and original frozen READ/native31 before real application20/collect16/copy15 zero-fuel abort, with no child IH or future failed run. Every original finite READ parser branch and exact returned heap/names/maps/raw counters/earlier I/O/remaining input are retained; terminal abort prevents resumption. Original NIL argument fetch, protected field domain and initial representation/host capacities remain explicit; initialized reachability is not asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseApplicationAbort SectorLisp.WasmBridge.RawGcBoundary.paired_precise_original_read_nil_collector_zero_abort
  ```

## Original nonempty READ and recursive fuel failure

A genuine nonempty original QUOTE argument now executes Eval22, NIL Evlis17 and alloc12 to form READ’s argument cell. Every original finite READ parser branch and Apply19 return is constructed before actual collect16/frontier-save/copy15 fuel abort. The abort propagates through ordinary Eval22/native21/global11 and an enclosing Evlis17 head, retaining all suspended frames, tail/alloc12, full READ-prefix state/maps/counters/memory and earlier ordered I/O/remaining input. The concrete READ and Evlis-head theorems have no child IH or future failed-run premise. These proofs were aided by Muse Spark and Codex.

Initial source fetch/liveness, representation/protected fields and host/physical capacities remain explicit. Same-binary initialized reachability, full all18 mutual induction, metadata/PRINT correspondence and other arbitrary failure/import paths remain open. No whole-interpreter checkbox is closed.

- **paired_precise_evlis_single_quote** — Construct complete actual Evlis17 with original QUOTE head, NIL tail and alloc12: full paired value-list heap/map/raw state/counters/I/O, exact four ticks and no child IH. Original source liveness, initial representation and allocation capacity remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseQuotedReadAbort SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_single_quote
  ```

- **paired_precise_original_read_quote_collector_zero_abort** — Construct a real nonempty quoted argument list before all original finite READ31 parser branches and Apply19 return, then actual application20/collect16 frontier-save/copy15 zero-fuel abort. No child IH or future failed run. Full returned heap/names/maps/counters/memory/earlier I/O/remaining input and terminal continuation are retained; initial source/protected-field/host/capacity duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseQuotedReadAbort SectorLisp.WasmBridge.RawGcBoundary.paired_precise_original_read_quote_collector_zero_abort
  ```

- **paired_precise_ordinary_collector_zero_abort** — Construct actual outer Eval22 tick/current node fetch/native21/global11 increment around SAME precise Evlis/Apply children and their real application20/collect16/copy15 abort. All outer label/local frames are suspended, no normal return synthesized; full current state/map/counters/I/O/input and no resumption retained. Successful children and initial source/representation duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseOrdinaryAbort SectorLisp.WasmBridge.RawGcBoundary.paired_precise_ordinary_collector_zero_abort
  ```

- **paired_precise_eval_original_read_quote_collector_zero_abort** — Derive every actual successful child for original nonempty quoted-argument READ and propagate its real GC fuel abort through complete ordinary Eval22/native21/global11. No child IH or future failed execution; full returned READ heap/names/maps/counters/memory/earlier I/O/input and all suspended frames survive. Original initial representation/liveness/capacity/protected domain remain explicit; initialized reachability is not asserted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseOrdinaryAbort SectorLisp.WasmBridge.RawGcBoundary.paired_precise_eval_original_read_quote_collector_zero_abort
  ```

- **paired_precise_evlis_original_read_quote_head_abort** — Construct actual Evlis17 head22 with original nonempty quoted-argument READ, then propagate real application20/collect16/copy15 fuel abort through all parent frames. No child IH/future failed run; full READ-prefix heap/names/map/counters/memory/earlier I/O/input retained. Exact pending tail and alloc12 cannot resume. Initial source/representation/liveness/protected/capacity duties remain explicit; the head does not return normally.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPreciseOrdinaryAbort SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_original_read_quote_head_abort
  ```

## Exact-cost original paired primitive bases

ATOM, EQ, CAR, CDR and CONS now construct complete actual Apply19 under the SAME precise paired contract used by READ and recursive callers, charging only their exact one/two source ticks while retaining arbitrary unread input. Source heap bijection and defined partial atomic fields transport every real fetch; CONS constructs the allocated output pairing. Together with existing Eval/Evlis NIL, QUOTE and finite symbol lookup, all nine pure bases have no child IH. These proofs were aided by Muse Spark and Codex.

Initial paired source/raw representation, defined-field inclusion/atom shape and CONS allocation/physical bounds remain explicit. This does not complete PRINT correspondence, original metadata annotation, all18 mutual induction, same-binary initialization/admitted host or arbitrary failure paths.

- **paired_precise_evaluation_apply_atom** — Construct complete actual Apply19 ATOM from original source fetches and initial paired heap/partial-field representation, retaining exact source tick cost, complete paired/raw state/maps/counters/memory/ordered I/O and arbitrary remaining input. No child IH or future target run. ATOM/EQ preserve typed classification/injectivity; CAR/CDR transport selected original fields; CONS constructs paired allocation with explicit source/physical capacity. Full metadata/PRINT/all18/initialization/host scope remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrecisePrimitives SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_apply_atom
  ```

- **paired_precise_evaluation_apply_eq** — Construct complete actual Apply19 EQ from original source fetches and initial paired heap/partial-field representation, retaining exact source tick cost, complete paired/raw state/maps/counters/memory/ordered I/O and arbitrary remaining input. No child IH or future target run. ATOM/EQ preserve typed classification/injectivity; CAR/CDR transport selected original fields; CONS constructs paired allocation with explicit source/physical capacity. Full metadata/PRINT/all18/initialization/host scope remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrecisePrimitives SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_apply_eq
  ```

- **paired_precise_evaluation_apply_car** — Construct complete actual Apply19 CAR from original source fetches and initial paired heap/partial-field representation, retaining exact source tick cost, complete paired/raw state/maps/counters/memory/ordered I/O and arbitrary remaining input. No child IH or future target run. ATOM/EQ preserve typed classification/injectivity; CAR/CDR transport selected original fields; CONS constructs paired allocation with explicit source/physical capacity. Full metadata/PRINT/all18/initialization/host scope remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrecisePrimitives SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_apply_car
  ```

- **paired_precise_evaluation_apply_cdr** — Construct complete actual Apply19 CDR from original source fetches and initial paired heap/partial-field representation, retaining exact source tick cost, complete paired/raw state/maps/counters/memory/ordered I/O and arbitrary remaining input. No child IH or future target run. ATOM/EQ preserve typed classification/injectivity; CAR/CDR transport selected original fields; CONS constructs paired allocation with explicit source/physical capacity. Full metadata/PRINT/all18/initialization/host scope remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrecisePrimitives SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_apply_cdr
  ```

- **paired_precise_evaluation_apply_cons** — Construct complete actual Apply19 CONS from original source fetches and initial paired heap/partial-field representation, retaining exact source tick cost, complete paired/raw state/maps/counters/memory/ordered I/O and arbitrary remaining input. No child IH or future target run. ATOM/EQ preserve typed classification/injectivity; CAR/CDR transport selected original fields; CONS constructs paired allocation with explicit source/physical capacity. Full metadata/PRINT/all18/initialization/host scope remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrecisePrimitives SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_apply_cons
  ```

## Original paired PRINT register traces

The original finite PRINT object/list/argument rules now transport through an arbitrary current heap pairing. Exact source register traces include the silent NUL clear and support any incoming AX/DX, so relocated environment words are handled explicitly. A genuine source tree constructs complete actual Apply19/PRINT28 and the full precise paired result once the displayed trace AX match and mapped alias width hold, with arbitrary unread input and exact cost+1 fuel. These proofs were aided by Muse Spark and Codex.

A short name can retain incoming DX in final AX. Incoming DX agreement is therefore not assumed by the trace/result construction; computed AX equality and mapped result width remain explicit. All original aliases and either GC order remain in scope. This does not close universal PRINT correspondence, original metadata/encoding, all18 mutual induction, initialized/admitted-host success or arbitrary failure paths.

- **paired_print_object_cost** — Transport every original finite object/name/list PRINT derivation through an arbitrary current heap pairing, retaining incoming raw registers, requests and exact cost. No target source/run premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintTransport SectorLisp.WasmBridge.RawGcBoundary.paired_print_object_cost
  ```

- **paired_print_list_cost** — Transport all proper, cell-tail and dotted source list constructors through the current heap pairing with identical raw registers, requests and cost; no GC traversal order restriction.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintTransport SectorLisp.WasmBridge.RawGcBoundary.paired_print_list_cost
  ```

- **paired_print_arguments_cost** — Transport the original NIL/non-NIL argument marker and initial CR through the same heap pairing, with identical incoming registers and exact cost.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintTransport SectorLisp.WasmBridge.RawGcBoundary.paired_print_arguments_cost
  ```

- **paired_print_builtin_alias** — Retain every original returned alias literally and the full printed source state under explicit encoded incoming DX agreement. This does not assert mapped alias identity or width.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintTransport SectorLisp.WasmBridge.RawGcBoundary.paired_print_builtin_alias
  ```

- **paired_print_object_register_trace** — Construct the exact source character/terminating-NUL register operations and all mapped object derivations for ANY incoming AX/DX, preserving requests/cost. No incoming DX agreement or target source/run premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintRegisterTrace SectorLisp.WasmBridge.RawGcBoundary.paired_print_object_register_trace
  ```

- **paired_print_list_register_trace** — Construct exact register operations for all original proper, cell-tail and dotted list constructors, supporting any mapped initial registers and identical requests/cost.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintRegisterTrace SectorLisp.WasmBridge.RawGcBoundary.paired_print_list_register_trace
  ```

- **paired_print_arguments_register_trace** — Derive the exact register trace including the original argument marker/initial CR, usable with any target initial registers; no target source/run is assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintRegisterTrace SectorLisp.WasmBridge.RawGcBoundary.paired_print_arguments_register_trace
  ```

- **PairedEvaluationState.printed** — The same printed requests preserve full original/actual heap, cache, BIOS world and partial atomic record pairing, with the current map unchanged.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintTraceResult SectorLisp.WasmBridge.RawGcBoundary.PairedEvaluationState.printed
  ```

- **paired_print_builtin_trace_result** — Construct a genuine original PRINT register trace under arbitrary current heap pairing; derive mapped builtin source on explicit computed target AX=encoded mapped result. Preserve original alias and derive target liveness from the heap cut.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintTraceResult SectorLisp.WasmBridge.RawGcBoundary.paired_print_builtin_trace_result
  ```

- **paired_precise_print_trace_result** — From a genuine original PRINT tree and initial paired/raw resources, construct full actual Apply19/PRINT28 and precise paired result on explicit trace AX match and mapped result width. No DX agreement, child IH, future target source/run or extra input-fuel reserve. These encoding duties are not discharged universally.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintTraceResult SectorLisp.WasmBridge.RawGcBoundary.paired_precise_print_trace_result
  ```

## Two-character PRINT register stability

Two exact source character operations erase dependence on both initial registers, including arbitrary silent NUL clears and further operations, and put AX in the atomic word range. For a fitting ORIGINAL PRINT result this derives both target AX matching and mapped-result width, constructing complete actual Apply19/PRINT28 and the precise paired result from the original tree. These proofs were aided by Muse Spark and Codex.

The source-generated trace must contain two character operations and the original alias must fit. Neither condition is asserted universally: short-name DX dependence and original large cell aliases remain in scope, along with metadata/all18 induction/initialized host/full failure duties. No whole-interpreter checkbox is closed.

- **print_register_ops_dx_equal** — Equal incoming DX stays equal through arbitrary exact character/silent-NUL operations, even when AX differs.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintRegisterStability SectorLisp.WasmBridge.RawGcBoundary.print_register_ops_dx_equal
  ```

- **print_register_ops_two_characters** — Two character operations erase dependence on both initial AX/DX despite arbitrary intervening/prefix/suffix operations; no source or target execution premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintRegisterStability SectorLisp.WasmBridge.RawGcBoundary.print_register_ops_two_characters
  ```

- **print_register_ops_two_characters_ax_small** — After two character operations, AX is below 32768 for arbitrary initial registers and silent/further operations; no heap-size bound.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintRegisterStability SectorLisp.WasmBridge.RawGcBoundary.print_register_ops_two_characters_ax_small
  ```

- **print_small_fitting_result_atom** — An original pointer satisfying PrintResultFits and encoding a word below 32768 is an atom; non-fitting large cell aliases are not equated with it.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintRegisterStability SectorLisp.WasmBridge.RawGcBoundary.print_small_fitting_result_atom
  ```

- **paired_precise_print_two_character_trace** — A genuine original PRINT tree generates its trace and complete precise actual Apply19/PRINT28 once that trace has two character operations and the ORIGINAL returned alias fits. Target AX matching and mapped-result width are DERIVED; no DX agreement, mapped-encoding premise, child IH or future target source/run. Short traces/non-fitting original aliases remain open in the full Goal.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintRegisterStability SectorLisp.WasmBridge.RawGcBoundary.paired_precise_print_two_character_trace
  ```

## Original cell PRINT source shape and precise calls

All original finite proper, cell-tail and dotted PRINT rules now derive exact two-character register traces, including nested lists, empty names and both NIL/non-NIL argument markers. For a fitting ORIGINAL returned alias, the source constructs complete actual Apply19/PRINT28 and the full precise paired result: source shape, target AX matching and mapped-result width are conclusions. The ORIGINAL NamedPrintCost wrapper retains its own metadata and unchanged names boundary. These proofs were aided by Muse Spark and Codex.

Original result fit and initial paired/raw/host representation remain explicit. No whole-heap8192 bound, DX agreement, supplied trace, child IH or future target source/run is required. Non-fitting original aliases, atomic short-name branches, metadata/all18 mutual/initialized host/full failure remain in the full Goal; no whole-interpreter checkbox is closed.

- **paired_print_list_two_character_trace** — All original finite proper/cell-tail/dotted lists derive exact register traces with two character operations and arbitrary paired incoming registers, preserving requests/cost; no event-count assumption or target source/run.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintCellTrace SectorLisp.WasmBridge.RawGcBoundary.paired_print_list_two_character_trace
  ```

- **paired_print_cell_object_trace** — Every original cell-object source derives two characters through its full finite nested list tree, including empty atom names, at arbitrary current heap pairing.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintCellTrace SectorLisp.WasmBridge.RawGcBoundary.paired_print_cell_object_trace
  ```

- **paired_print_cell_arguments_trace** — Both original NIL/non-NIL argument markers preserve the source-derived two-character cell trace; CR/LF is not counted as two character operations.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintCellTrace SectorLisp.WasmBridge.RawGcBoundary.paired_print_cell_arguments_trace
  ```

- **paired_precise_print_cell** — Every original finite cell PRINT source constructs complete actual Apply19/PRINT28/full precise paired result when the ORIGINAL returned alias fits. Source constructors derive two-character shape, target AX match and mapped width; no DX agreement, trace premise, child IH or future target source/run. Non-fitting original aliases remain in full scope.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintCellTrace SectorLisp.WasmBridge.RawGcBoundary.paired_precise_print_cell
  ```

- **paired_precise_evaluation_named_print_cell** — ORIGINAL NamedPrintCost and unchanged names boundary construct full precise paired cell PRINT for a fitting original result. Retain original metadata/source and initial raw/host duties; no refreshed metadata, child IH or target execution is substituted.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintCellTrace SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_named_print_cell
  ```

## Original atomic PRINT registers and precise calls

The original atomic PRINT zero/one/many-name and NIL/non-NIL marker rules now have a complete raw AX formula. Every finite atomic argument source constructs exact target registers under the mapped environment, retaining all names and short DX-dependent branches. Stable name/marker cases derive target AX matching and mapped-result width, then construct complete actual Apply19/PRINT28 and the precise paired result for a fitting original alias. A live ORIGINAL atomic environment also constructs that result for ALL names, including both short cases. ORIGINAL NamedPrintCost metadata and unchanged name boundaries are preserved. These proofs were aided by Muse Spark and Codex.

Original returned-alias fit and initial paired/raw/host representation remain explicit. Stable-source-name/marker conditions or a live original atomic environment distinguish the two full-call theorems; neither is asserted universally. No whole-heap8192 bound, supplied trace, DX agreement, child IH or future target source/run is assumed. Non-fitting original aliases, short cell-environment cases, metadata/all18 mutual induction/initialized host/full failure remain in the full Goal; no whole-interpreter checkbox is closed.

- **name_print_registers_one** — A single original name byte leaves incoming DX in final AX followed by silent AL clearing; retain raw registers without pointer normalization.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAtomRegisters SectorLisp.WasmBridge.RawGcBoundary.name_print_registers_one
  ```

- **name_print_registers_many** — Two or more original name bytes leave AX0x0e00 independently of both incoming registers, including arbitrary later bytes and silent NUL clearing.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAtomRegisters SectorLisp.WasmBridge.RawGcBoundary.name_print_registers_many
  ```

- **atom_print_registers_ax_cases** — Complete original NIL/non-NIL marker and zero/one/many name AX formula. Both short DX-dependent cases are explicit; raw AX is not equated with every typed original alias.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAtomRegisters SectorLisp.WasmBridge.RawGcBoundary.atom_print_registers_ax_cases
  ```

- **atom_print_registers_stable** — Static source-name/marker stable cases derive identical source/target AX and atomic range under any changed environment; no mapped DX equality or machine/source run premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAtomRegisters SectorLisp.WasmBridge.RawGcBoundary.atom_print_registers_stable
  ```

- **paired_print_atom_arguments_registers** — Every original finite atomic argument PRINT tree derives exact mapped-environment registers and the target atomic source on any heap, retaining all name lengths/markers/requests/cost. No stability, fit, target source/run or DX agreement premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAtomRegisters SectorLisp.WasmBridge.RawGcBoundary.paired_print_atom_arguments_registers
  ```

- **atom_print_registers_atomic_environment_small** — A live atomic ORIGINAL environment makes AX atomic for all original zero/one/many name and marker cases, including both short DX-dependent cases; no name stability or whole heap bound.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAtomRegisters SectorLisp.WasmBridge.RawGcBoundary.atom_print_registers_atomic_environment_small
  ```

- **paired_precise_print_atom_stable** — Original stable atomic PRINT and fitting original alias derive target AX match/mapped width and complete actual Apply19/PRINT28/full precise paired state/maps/counters/memory/I/O/input/cost. Static source-name/marker stability and initial representation remain explicit; no DX agreement/trace/child IH/future target run.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintAtom SectorLisp.WasmBridge.RawGcBoundary.paired_precise_print_atom_stable
  ```

- **paired_precise_evaluation_named_print_atom_stable** — ORIGINAL NamedPrintCost and unchanged names boundary construct full precise paired stable atomic PRINT for fitting original result; preserve original metadata and initial raw/host duties, no refreshed metadata.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintAtom SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_named_print_atom_stable
  ```

- **paired_precise_print_atomic_environment** — ALL original atomic names/markers, including empty/one-byte short cases, construct complete precise actual Apply19/PRINT28 with a live ORIGINAL atomic environment and fitting original alias. Target AX match/mapped width derived, no stable-name/trace/DX-equality/child IH/future target run.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintAtom SectorLisp.WasmBridge.RawGcBoundary.paired_precise_print_atomic_environment
  ```

- **paired_precise_evaluation_named_print_atomic_environment** — ORIGINAL NamedPrintCost retains its own metadata/name boundary and full precise paired result for every atomic name with live original atomic environment/fitting original alias. Non-fitting aliases and short cell-environment branches stay in full scope.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedPrintAtom SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_named_print_atomic_environment
  ```

## All original PRINT trees and actual raw returned values

EVERY original finite PRINT tree now constructs complete actual Apply19/PRINT28 with its exact observed returned-value shape, preserving every original alias, zero/one/many atomic names, short cell environments, both argument markers and all proper/cell-tail/dotted lists. Canonical width/liveness are derived from exact source register operations and initial environment liveness; no original returned-fit, stable-name, trace, target source or future execution is supplied. Full paired state, saved map, raw counters/memory, ordered I/O, arbitrary unread input and exact cost+1 remain. ORIGINAL NamedPrintCost metadata/name boundaries are preserved. These proofs were aided by Muse Spark and Codex.

Atomic actual values use the displayed mapped-environment register formula; cell actual values decode the original AX word after source-derived register independence. This is a complete PRINT raw-result observation connection. Mapped original alias identity is a separate duty and is not asserted universally; existing original alias counterexamples remain unchanged. Initial paired/raw/host representation and environment liveness are explicit. Full typed source/all18 mutual induction, metadata annotation, same-binary initialization/admitted host and arbitrary failure scope remain open; no whole-interpreter checkbox is closed.

- **print_clear_pointer** — Canonical silent AL clearing preserves returned pointer fit/liveness and exact encoded word; only that pointer must fit, no whole heap bound or arbitrary raw alignment assumption.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintClearPointer SectorLisp.WasmBridge.RawGcBoundary.print_clear_pointer
  ```

- **print_cleared_environment_pointer** — ANY live original environment, including large cell aliases, derives a fitting live canonical cleared pointer and exact clearLow word. Original alias identity is not assumed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintClearPointer SectorLisp.WasmBridge.RawGcBoundary.print_cleared_environment_pointer
  ```

- **atom_print_result_correct** — Every original atomic name/marker length computes a fitting live canonical pointer with exact AX encoding from environment liveness; returned width/liveness are conclusions, including short cell environments.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAtomCanonical SectorLisp.WasmBridge.RawGcBoundary.atom_print_result_correct
  ```

- **paired_precise_print_atom_canonical_word** — EVERY original finite atomic PRINT tree and EVERY original returned alias constructs complete actual Apply19/PRINT28 with exact computed canonical word, full paired/raw state/maps/counters/memory/ordered I/O/input/cost. Initial representation/environment liveness explicit; no original result-fit/stable-name/target source/run premise. Actual value displayed separately from mapped original identity.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAtomCanonical SectorLisp.WasmBridge.RawGcBoundary.paired_precise_print_atom_canonical_word
  ```

- **paired_precise_named_print_atom_canonical_word** — ORIGINAL NamedPrintCost and unchanged metadata/name boundary preserve all atomic aliases/short cell environments while deriving the actual canonical result/full paired raw state. Raw observation connection is not typed source identity.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAtomCanonical SectorLisp.WasmBridge.RawGcBoundary.paired_precise_named_print_atom_canonical_word
  ```

- **paired_precise_print_cell_canonical_word** — ALL original finite cell PRINT aliases derive complete actual canonical returned word/full paired raw result from source-derived register independence and canonical width/liveness. No original alias fit, DX equality, supplied trace or future target source/run; mapped alias identity not claimed.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAtomCanonical SectorLisp.WasmBridge.RawGcBoundary.paired_precise_print_cell_canonical_word
  ```

- **paired_precise_print_raw_result** — EVERY original finite PRINT tree/returned alias/name/list/argument marker derives complete actual Apply19/PRINT28 with fitting observed value shape/full paired raw state/maps/counters/memory/I/O/input/exact cost+1. Initial representation/environment liveness explicit; target source/run and returned width are conclusions. Full typed all18/source/initialization/host correspondence remains open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAtomCanonical SectorLisp.WasmBridge.RawGcBoundary.paired_precise_print_raw_result
  ```

- **paired_precise_named_print_raw_result** — ORIGINAL NamedPrintCost supplies unchanged metadata/name boundaries to the complete raw result connection for every original PRINT alias/name/list. Exact actual value shape displayed; raw observation correctness does not replace typed all18/full Goal correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintAtomCanonical SectorLisp.WasmBridge.RawGcBoundary.paired_precise_named_print_raw_result
  ```

## Recursive PRINT output and event failure execution

Every stored finite name prefix now constructs its successful actual native33/put32 calls and the next concrete output/event exception. The exact tick store, earlier byte/events and all suspended constant/label/native contexts survive. CR can fail on its first byte/event, retaining LF and packed-register arithmetic rather than resuming them. Complete atom object34, native35 with any tail, and cell object34→list35→atomic object34 retain their real entry ticks, CAR/CDR reads, marker output, name prefixes and unexecuted tail/return/local5 suffixes. No child failure, future machine run or synthetic return is supplied. These proofs were aided by Muse Spark and Codex.

Initial name/heap/memory/fuel/capacity and no-mutation duties remain explicit. These paths establish concrete recursive PRINT output/event failures, not mutation failures, every list-tail guard, complete Apply19/PRINT28 or recursive Eval integration, initialized host reachability, JavaScript signed counts or whole-interpreter failure correctness. Those original requirements and all original aliases/metadata/mixed-GC/success requirements remain open; no whole-interpreter checkbox is closed.

- **name_recursive_host_limit_failure** — Every stored finite name prefix constructs its successful native33/put32 executions and the next actual output/event exception, retaining full suspended frames, I/O and exact tick store. Initial memory/fuel/capacities/no mutations explicit; no child failure or future run.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.NameRecursiveHostFailure SectorLisp.WasmBridge.name_recursive_host_limit_failure
  ```

- **print_prefix_state** — The explicit actual PRINT tick store retains memory and has exact remaining fuel/steps after any fitting prefix. This is a tick invariant, not initialization or all failure correctness.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.NameRecursiveHostFailure SectorLisp.WasmBridge.print_prefix_state
  ```

- **name_recursive_output_limit_failure** — Every successful name prefix reaches the next byte at output capacity; appended failing byte/hit, earlier I/O/ticks and suspended recursive contexts are retained. Concrete initial capacities/memory/no mutations explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.NameRecursiveHostFailure SectorLisp.WasmBridge.name_recursive_output_limit_failure
  ```

- **name_recursive_event_limit_failure** — Every successful name prefix reaches the next byte at event capacity; appended failing byte/event/hit and earlier I/O/ticks remain, with LF/register/tail contexts suspended. Concrete initial output room/memory/no mutations explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.NameRecursiveHostFailure SectorLisp.WasmBridge.name_recursive_event_limit_failure
  ```

- **object_atom_recursive_host_limit_failure** — Complete actual atom object34/tick/hit and arbitrary successful native33 prefix reach a concrete output/event exception; name/object/return/list suffixes remain suspended. No supplied child failure/run; initial bounds/no mutations explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ObjectRecursiveHostFailure SectorLisp.WasmBridge.object_atom_recursive_host_limit_failure
  ```

- **list_head_atom_host_limit_failure** — Actual list head emits marker then constructs the complete object34/name33 prefix exception, preserving earlier marker/name I/O and exact ticks while local5/all tails stay suspended. Initial stored locals/bounds/no mutations explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ListRecursiveHostFailure SectorLisp.WasmBridge.list_head_atom_host_limit_failure
  ```

- **list_native_atom_head_host_limit_failure** — Complete native35 with ANY list tail executes tick/CAR/CDR/marker/atomic object34/arbitrary name33 prefix before a concrete output/event exception, preserving all caller contexts. Initial heap/memory/capacities/no mutations explicit; no future failure/run.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ListRecursiveHostFailure SectorLisp.WasmBridge.list_native_atom_head_host_limit_failure
  ```

- **object_cell_atom_head_host_limit_failure** — Complete cell object34→list35→atomic object34→recursive name33 executes both outer ticks/field reads/marker/name prefix before output/event exception. ANY list tail and all unexecuted contexts retained; initial heap/memory/capacities/no mutations explicit. Full Apply/PRINT/GC/initialized host still open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ObjectCellHostFailure SectorLisp.WasmBridge.object_cell_atom_head_host_limit_failure
  ```

## Complete raw Apply19 PRINT28 host limit failures

Complete actual Apply19/PRINT28 now constructs its tick, every dispatch check, both first-argument field calls, hit17, register packing, both NIL/CR and non-NIL marker paths, atom object34 and every successful name33 prefix before a concrete output/event exception. Exact tick store, earlier bytes/events and suspended Apply/PRINT/object/name/decoder/return contexts remain. The raw-record theorem derives name bytes/non-NUL/atom/memory capacities from current ORIGINAL records. No name-memory oracle, child failure, future run or synthetic normal return is supplied. These proofs were aided by Muse Spark and Codex.

Initial raw representation/heap fetch/fuel/host capacities and no-mutation duties remain explicit. This establishes complete actual raw Apply19/PRINT28 for these atomic-prefix output/event failures. Arbitrary other recursive Eval/list-tail/GC/mutation failures, initialized reachability/admitted host/signed counts, original typed aliases/all18/metadata/mixed-GC/success remain open; no whole-interpreter checkbox is closed.

- **apply_print_arguments_host_prefix** — Exact actual NIL/CR and non-NIL marker/object34 prefix retains selected frame and register/host-world value, without executing the object. Initial locals/encoding/marker capacities/no mutations explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedApplyPrintHostFailure SectorLisp.WasmBridge.apply_print_arguments_host_prefix
  ```

- **apply_print_body_atom_host_limit_failure** — Complete PRINT28 body constructs hit17/register packing/BOTH markers/atomobject34/arbitrary successful name33 prefix and concrete output/event exception, retaining decoder/return contexts and exact store/I/O. Initial runtime/name/memory/capacity/no mutations explicit; no child failure/run.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedApplyPrintHostFailure SectorLisp.WasmBridge.apply_print_body_atom_host_limit_failure
  ```

- **apply_print_atom_host_limit_failure** — Complete actual Apply19 tick/dispatch/both field reads and PRINT28 BOTH marker cases reach arbitrary name-prefix output/event failure with exact store/earlier I/O/full suspended native contexts. Initial state/heap fetch/name/memory/capacities/no mutations explicit; no supplied child failure/future run or synthetic return.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedApplyPrintHostFailure SectorLisp.WasmBridge.apply_print_atom_host_limit_failure
  ```

- **raw_apply_print_atom_host_limit_failure** — Current ORIGINAL records derive name bytes/non-NUL/atom/memory capacities and construct complete actual raw-record Apply19PRINT28 with BOTH markers, arbitrary successful name-prefix output/event exception, exact store/ticks/earlier I/O/suspended callers. Initial raw state/fuel/host capacities/no mutations explicit; no name memory oracle, child failure/run. Other mutation/GC/failures/initialized host/full Goal stay open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrintHostFailure SectorLisp.WasmBridge.RepairedReader.raw_apply_print_atom_host_limit_failure
  ```

## Full application and ordinary Eval PRINT host faults

Complete ordinary Eval22 now constructs its tick, CAR/CDR, native21 and dynamic11 increment, then original single QUOTE/NIL Evlis17 and alloc12, application20 and the complete raw Apply19/PRINT28 atomic name-prefix output/event fault. Both paired heap/maps and full raw-record state survive at the successful prefix and precise fault store, with earlier I/O, pending input and all suspended outer native/collector/PRINT continuations. A separate application theorem composes a SAME precise Evlis construction with the actual raw PRINT fault, without a second IH. No child IH, future fault/run or normal return is supplied in the original QUOTE or Eval22 constructions. These proofs were aided by Muse Spark and Codex.

Initial source fetch/name records, liveness, allocation, raw representation, fuel and host capacities remain explicit; no mutations are admitted here. Successful prefix capacity is charged separately from PRINT's failing call. These are concrete output/event failure paths, not all recursive guards/import/GC/mutation failures or initialized host reachability. Original typed all18/aliases/metadata/mixed-GC/success obligations and the initialized alias counterexample remain; no whole-interpreter checkbox is closed.

- **print_prefix_frame** — Every finite actual PRINT tick prefix preserves all non-counter globals and memory instances.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintFaultState SectorLisp.WasmBridge.print_prefix_frame
  ```

- **list_print_prefix_state** — The list/count view retains exact fuel and wrapping steps through arbitrary PRINT tick prefixes.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintFaultState SectorLisp.WasmBridge.list_print_prefix_state
  ```

- **afterPrintPrefix** — Full raw-record evaluator state retains heap, cache, ordered names, limits, pending input, dynamic count and memory through arbitrary PRINT prefixes.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintFaultState SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.afterPrintPrefix
  ```

- **afterApplyPrintPrefix** — Actual Apply19 entry and object34/name33 tick prefix retain every raw field at the precise fault store.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPrintFaultState SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.afterApplyPrintPrefix
  ```

- **paired_precise_application_print_atom_host_limit_failure** — Complete application20 constructs a precise Evlis success prefix followed by the actual raw Apply19PRINT28 atomic name-prefix output/event fault; paired heap/map, raw prefix/fault state, earlier I/O and suspended collector/callers survive. No second IH/future failure/run.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedApplicationPrintHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_application_print_atom_host_limit_failure
  ```

- **paired_precise_application_quote_print_host_limit_failure** — Genuine original single QUOTE/NIL/alloc12 Evlis constructs the complete application20PRINT failure without a child IH, future fault or run; initial source/raw/fuel/host capacities/no mutations explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedApplicationPrintHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_application_quote_print_host_limit_failure
  ```

- **paired_precise_ordinary_quote_print_host_limit_failure** — Actual Eval22 tick/CAR-CDR/native21/dynamic11 and original QUOTE/NIL/alloc12 application20 construct the full raw Apply19PRINT28 output/event fault; full paired/raw prefix/fault state and pending outer callers/collector retained. No child IH/future failure/run; initialized reachability/other guards/mutations/whole Goal open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedOrdinaryPrintHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_ordinary_quote_print_host_limit_failure
  ```

## Complete cell-first PRINT application and Eval host faults

Complete cell-first PRINT28 now constructs both argument markers, cell object34, list35, opening byte40, atomic head object34 and arbitrary successful name33 prefixes before a concrete output/event exception. Apply19 supplies its actual entry tick/dispatch/both argument fields; current ORIGINAL records derive the raw name-memory duties. Full application20 and ordinary Eval22 construct original cell-valued QUOTE/NIL/alloc12 prefixes before that entire failure path, preserving the existing cell through allocation and transporting its actual fields through paired heaps/maps. Exact raw prefix/fault states, earlier I/O, ANY unexecuted list tail and all native/collector/PRINT contexts survive. No child IH, future failure/run or normal return is supplied in the original QUOTE and Eval22 theorems. These proofs were aided by Muse Spark and Codex.

Initial original cell/head fetch, source liveness/allocation, raw representation, fuel/host capacities and no-mutation duties remain explicit. These are cell-first PRINT paths with an atomic head failure; success of arbitrary list heads followed by tail faults, other guards/import/GC/mutations, initialized host/signed counts and original typed all18/aliases/metadata/mixed-GC/success remain open. The original initialized alias counterexample is preserved; no whole-interpreter checkbox is closed.

- **apply_print_body_cell_host_limit_failure** — Complete actual PRINT28 body constructs BOTH markers, cell object34/list35/open40/atomic head object34/arbitrary successful name33 prefix and concrete output/event fault, retaining ANY list tail and decoder/return contexts. Initial memory/cell fetch/name/fuel/host capacities/no mutations explicit; no future failure/run.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedApplyPrintCellHostFailure SectorLisp.WasmBridge.apply_print_body_cell_host_limit_failure
  ```

- **apply_print_cell_host_limit_failure** — Complete actual Apply19 tick/dispatch/both argument fields followed by full cell-first PRINT28 output/event fault. Original initial cell/head fetch and representation derive physical capacities; ANY list tail remains suspended, no child failure/run.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedApplyPrintCellHostFailure SectorLisp.WasmBridge.apply_print_cell_host_limit_failure
  ```

- **raw_apply_print_cell_host_limit_failure** — Current ORIGINAL records derive name bytes/no-NUL/atom/memory capacities and construct the actual raw Apply19PRINT28 cell-first/open40/atomic head/name-prefix output/event fault. BOTH markers/ANY list tail/exact store/earlier I/O retained; initial raw/fetch/fuel/host capacities/no mutations explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawPrintCellHostFailure SectorLisp.WasmBridge.RepairedReader.raw_apply_print_cell_host_limit_failure
  ```

- **paired_precise_application_print_cell_host_limit_failure** — SAME precise Evlis prefix then actual raw Apply19PRINT28 cell-first host fault; source cell/head fetch transports through the returned paired heap/map, full raw prefix/fault states and suspended application/collector/PRINT/native callers survive. No second IH/future failure/run.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedApplicationPrintCellHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_application_print_cell_host_limit_failure
  ```

- **paired_precise_application_quote_print_cell_host_limit_failure** — Genuine original cell-valued QUOTE/NIL/alloc12 constructs the full application20/cell-first PRINT fault without a child IH/future failure/run. Existing cell preserved across allocation; source liveness/raw/fuel/host capacities/no mutations explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedApplicationPrintCellHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_application_quote_print_cell_host_limit_failure
  ```

- **paired_precise_ordinary_quote_print_cell_host_limit_failure** — Actual Eval22 tick/CAR-CDR/native21/dynamic11 before original cell-valued QUOTE/NIL/alloc12/application20/raw Apply19PRINT28 cell/open40/atomic head/name-prefix output-event fault. Full paired/raw state/earlier I/O/ANY list tail/pending native and collector contexts retained; no child IH/future failure/run. Other guards/mutations/initializedhost/full Goal remain open.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedOrdinaryPrintCellHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_ordinary_quote_print_cell_host_limit_failure
  ```

## Original successful list heads before tail host faults

Complete native35 now constructs any finite ORIGINAL successful head from its PrintObjectCost derivation before a concrete tail host fault. The dotted branch selects non-cell/non-NIL, executes hit37/marker249/atom object34 and arbitrary successful name33 prefixes, leaving close41/put32 pending. The cell-tail branch selects its real block, executes hit36/nested native35/space32/atomic head object34/name33 prefixes and retains ANY further tail and both list callers. Both paths retain exact successful head/fault stores, fuel/wrapping steps, earlier bytes/events and store frames. Current ORIGINAL records derive the raw name/heap memory and both FULL raw-record head/fault states. No head IH, child failure, future run or successor raw state is supplied. These proofs were aided by Muse Spark and Codex.

The head is constructed with reserve=0; output and event capacities are derived separately so the failing event is never reserved as a successful event. Initial source/head certificate, heap/name memory, fuel/host capacities and no mutations stay explicit. Dotted atomic tail or cell-tail atomic head faults are established after arbitrary finite successful heads; arbitrary deeper/mixed failures, PRINT Apply/Eval callers for these tail paths, other guards/import/GC/mutations, initialized host/signed counts and original all18/aliases/metadata/mixed-GC/success remain open. The initialized alias counterexample is preserved; no whole-interpreter checkbox closes.

- **list_dotted_atom_host_limit_failure** — Actual dotted hit37/marker249/atom object34/arbitrary name33 prefix reaches output/event fault; close41/put32 remains pending. Initial stored name/state/fuel/host capacity/no mutations explicit, no child failure/run.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ListDottedHostFailure SectorLisp.WasmBridge.list_dotted_atom_host_limit_failure
  ```

- **list_dotted_suffix_atom_host_limit_failure** — Actual non-cell/non-NIL tail selection and dotted host fault retain every list/native context without a normal return.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ListDottedHostFailure SectorLisp.WasmBridge.list_dotted_suffix_atom_host_limit_failure
  ```

- **list_native_original_head_dotted_host_limit_failure** — Complete native35 constructs ANY finite ORIGINAL successful head from PrintObjectCost, then actual dotted atomic tail/name-prefix output/event fault. Exact head/fault states, earlier I/O and frames retained; no head IH/future failure/run. Separate output/event capacity duties avoid reserving the failed event.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ListDottedHostFailure SectorLisp.WasmBridge.list_native_original_head_dotted_host_limit_failure
  ```

- **raw_list_original_head_dotted_host_limit_failure** — Current ORIGINAL raw records derive name/non-NUL/heap memory and complete native35 successful arbitrary finite head then dotted tail fault, retaining FULL raw-record state at head and fault stores with earlier I/O/frames/pending close/native callers. Initial source/raw/fuel/capacity/no mutations explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawListDottedHostFailure SectorLisp.WasmBridge.RepairedReader.raw_list_original_head_dotted_host_limit_failure
  ```

- **list_cons_atom_head_host_limit_failure** — Actual cell-tail hit36/loads then complete native35 space32/atomic head object34/name-prefix output/event fault; ANY further child tail and return stay suspended, no supplied future run/fault.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ListConsHostFailure SectorLisp.WasmBridge.list_cons_atom_head_host_limit_failure
  ```

- **list_cons_suffix_atom_head_host_limit_failure** — Actual cell-tail selection/block/label/native contexts precede complete recursive list35 atomic head host fault; retain every unexecuted list/native caller.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ListConsHostFailure SectorLisp.WasmBridge.list_cons_suffix_atom_head_host_limit_failure
  ```

- **list_native_original_head_cons_host_limit_failure** — Complete native35 source-generated ANY finite ORIGINAL successful head, then cell-tail/hit36/nested native35/space32/atomic head/name-prefix host fault. Exact head/fault states/I/O/frames/ANY later tail and both list callers survive; no head IH/future failure/run.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ListConsHostFailure SectorLisp.WasmBridge.list_native_original_head_cons_host_limit_failure
  ```

- **raw_list_original_head_cons_host_limit_failure** — Current ORIGINAL raw records derive names/non-NUL/heap memory for complete native35 original successful arbitrary head then cell-tail nested atomic head fault. FULL raw head/fault states, exact counters/earlier I/O/frames/pending native/ANY later tails retained. No head IH/future failed run/successor raw state; initial source/raw/fuel/capacity/no mutations explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawListConsHostFailure SectorLisp.WasmBridge.RepairedReader.raw_list_original_head_cons_host_limit_failure
  ```

## Original successful heads and tail faults through object34

The real object34 cell call now constructs its native entry, tick, unsigned tag check and native35 arguments before an arbitrary finite ORIGINAL successful head and a concrete dotted atomic tail or cell-tail nested atomic head host failure. The extra object tick is charged exactly: headCost+2 before the tail, followed by printed.length+2 (dotted) or printed.length+3 (cell-tail). Successful head/fault stores, wrapping counters, earlier bytes/events and frames survive with every suspended object/list caller, close41 and ANY further tail. Current ORIGINAL records derive physical name/heap invariants and both FULL raw-record head/fault states. No head IH, child failure, future run or successor raw state is supplied. These proofs were aided by Muse Spark and Codex.

Initial source/head certificate, raw memory, fuel, separate output/event capacities and no mutations remain explicit. The source-generated head uses reserve=0 and does not reserve the failing event. The complete Apply19 PRINT28 and Eval callers for these tail failures, arbitrary deeper/mixed faults, other guards/imports/READ-GC/mutations, initialized host/signed counts and original all18/aliases/metadata/mixed-GC/success remain open. The initialized alias counterexample is preserved; no whole-interpreter checkbox closes.

- **object_cell_list_host_prefix** — Actual object34 cell call, native entry, tick and unsigned tag/argument path reach native35 without any host effect or child execution premise. Initial state/instance/positive fuel/cell tag are explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ObjectCellTailHostFailure SectorLisp.WasmBridge.object_cell_list_host_prefix
  ```

- **object_cell_original_head_dotted_host_limit_failure** — Complete actual object34 cell/native35 call constructs ANY finite ORIGINAL successful head and dotted atomic tail name-prefix output/event failure. Exact head/fault states and wrapping counters charge headCost+2 before the tail; earlier I/O, frames and every object/list/close41 continuation survive. No head IH, child fault, future run or successor state. Initial source/memory/fuel/separate host capacities/no mutations explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ObjectCellTailHostFailure SectorLisp.WasmBridge.object_cell_original_head_dotted_host_limit_failure
  ```

- **object_cell_original_head_cons_host_limit_failure** — Complete actual object34 cell/native35 call constructs ANY finite ORIGINAL successful head then cell-tail block/hit36/nested35/space32/atomic head name-prefix output/event failure. Exact head/fault states, wrapping counters and earlier I/O/frames retained with every object/list caller and ANY further tail; no future run/fault/IH. Initial source/memory/fuel/separate host capacities/no mutations explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.ObjectCellTailHostFailure SectorLisp.WasmBridge.object_cell_original_head_cons_host_limit_failure
  ```

- **raw_object_cell_original_head_dotted_host_limit_failure** — Current ORIGINAL records derive physical name/non-NUL/heap invariants and complete actual object34 cell/native35 original successful head then dotted atomic tail fault. FULL raw-record state at head and fault stores, exact counters, earlier I/O and frames retained; all object/list/close41 callers pending. Initial source/raw/fuel/capacities/no mutations explicit, no future run/fault/IH/successor raw state.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawObjectCellTailHostFailure SectorLisp.WasmBridge.RepairedReader.raw_object_cell_original_head_dotted_host_limit_failure
  ```

- **raw_object_cell_original_head_cons_host_limit_failure** — Current ORIGINAL records derive physical name/non-NUL/heap invariants and complete actual object34 cell/native35 original successful head then cell-tail nested atomic head fault. FULL raw head/fault states, exact counters/I/O/frames and all object/list/ANY further tail contexts survive; initial source/raw/fuel/capacities/no mutations explicit, no future run/fault/IH/successor raw state.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawObjectCellTailHostFailure SectorLisp.WasmBridge.RepairedReader.raw_object_cell_original_head_cons_host_limit_failure
  ```

## Original successful heads and tail faults through Apply19 PRINT28

Complete actual Apply19 now constructs its tick/dispatch/BOTH argument field reads, PRINT28 hit17/register packing and BOTH NIL/non-NIL marker cases, then ANY finite ORIGINAL successful head before a concrete dotted atomic tail or cell-tail nested atomic head output/event failure. The PRINT28 head prefix charges headCost+2; Apply19 charges headCost+3 before the remaining printed.length+2 (dotted) or printed.length+3 (cell-tail). Both successful head/fault stores, exact wrapping counters, ordered marker/head/tail I/O and the full initial-store frame survive with every object/list/Apply/close41/decoder/return/ANY further tail context suspended. Current ORIGINAL records derive physical names/non-NUL/heap invariants and both FULL raw-record head/fault states. No head IH, child failure, future run or successor raw state is supplied. These proofs were aided by Muse Spark and Codex.

Initial original head certificate, raw memory/fetch/locals/fuel, separate output/event capacities and no mutations remain explicit. The source-generated successful head uses reserve=0 and never reserves the failing event. Paired Evlis/application20/Eval22 callers for these tail faults, arbitrary deeper/mixed faults, other guards/imports/READ-GC/mutations, initialized host/signed counts and original all18/aliases/metadata/mixed-GC/full success/failure remain open. The initialized alias counterexample is preserved; no whole-interpreter checkbox closes.

- **apply_print_body_cell_tail_prefix** — Actual PRINT28 hit17/register packing and BOTH NIL/non-NIL marker cases construct a cell object34 prefix with exact frame/world. Initial state/argument encoding/locals/marker capacities/no mutations explicit; no child execution premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedApplyPrintTailHostFailure SectorLisp.WasmBridge.apply_print_body_cell_tail_prefix
  ```

- **apply_print_body_original_head_dotted_host_limit_failure** — Complete PRINT28 BOTH markers constructs ANY finite ORIGINAL successful head, then dotted atomic tail name-prefix output/event failure. Exact headCost+2/head-fault states, earlier marker/head I/O and frames retained; object/list/close41/decoder/return stay pending. No head IH, child failure, future run or successor state; initial source/memory/fuel/separate capacities/no mutations explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedApplyPrintTailHostFailure SectorLisp.WasmBridge.apply_print_body_original_head_dotted_host_limit_failure
  ```

- **apply_print_body_original_head_cons_host_limit_failure** — Complete PRINT28 BOTH markers constructs ANY finite ORIGINAL successful head, then cell-tail block/hit36/nested35/space32/atomic head name-prefix output/event failure. Exact headCost+2/head-fault states/I/O/frames and ANY further tail/object/list/decoder contexts retained; no head IH/future failure/run/successor state. Initial source/memory/fuel/separate capacities/no mutations explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedApplyPrintTailHostFailure SectorLisp.WasmBridge.apply_print_body_original_head_cons_host_limit_failure
  ```

- **apply_print_original_head_dotted_host_limit_failure** — Complete actual Apply19 tick/dispatch/BOTH argument field reads/PRINT28 BOTH markers constructs arbitrary finite ORIGINAL successful head then dotted atomic tail name-prefix fault. Exact headCost+3/head-fault states, earlier I/O and full initial-store frame retained with every suspended native/decoder/return context. No head IH/future failure/run/successor state; initial source/memory/fetch/fuel/separate capacities/no mutations explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedApplyPrintTailHostFailure SectorLisp.WasmBridge.apply_print_original_head_dotted_host_limit_failure
  ```

- **apply_print_original_head_cons_host_limit_failure** — Complete actual Apply19 tick/dispatch/BOTH argument field reads/PRINT28 BOTH markers constructs arbitrary finite ORIGINAL successful head then cell-tail nested atomic head name-prefix fault. Exact headCost+3/full head-fault states, earlier I/O and initial-store frame retained; every list/object/Apply/decoder/ANY further tail context pending. No future failure/run/IH/successor state; initial duties explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedApplyPrintTailHostFailure SectorLisp.WasmBridge.apply_print_original_head_cons_host_limit_failure
  ```

- **raw_apply_print_original_head_dotted_host_limit_failure** — Current ORIGINAL records derive physical names/non-NUL/heap invariants and SAME full actual Apply19 PRINT28 BOTH markers/original successful head/dotted tail fault. Both head and fault stores retain FULL raw records, exact headCost+3 counters/ordered I/O/frames; no head IH/child failure/future run/successor raw state. Initial source/raw/fuel/separate capacities/no mutations and other failures explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawApplyPrintTailHostFailure SectorLisp.WasmBridge.RepairedReader.raw_apply_print_original_head_dotted_host_limit_failure
  ```

- **raw_apply_print_original_head_cons_host_limit_failure** — Current ORIGINAL records derive physical names/non-NUL/heap invariants and SAME full actual Apply19 PRINT28 BOTH markers/original successful head/cell-tail nested atomic head fault. Both FULL raw head-fault states/exact headCost+3 counters/earlier I/O/frames and all Apply/list/decoder/ANY further tail contexts retained; no future failure/run/IH/successor raw state. Initial original duties explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedRawApplyPrintTailHostFailure SectorLisp.WasmBridge.RepairedReader.raw_apply_print_original_head_cons_host_limit_failure
  ```

The SAME complete Apply19/PRINT28 tail failures are now constructed from the ORIGINAL finite head/fetches at ANY current paired raw heap. Source induction derives a target head with identical requests/cost for ANY incoming registers, constructing its output registers rather than assuming DX agreement or register stability. Atomic heads including empty names and arbitrary finite nested lists remain. Both FULL raw head/fault states, exact counters, ordered I/O, frames and every pending caller are retained without a target source/run or fitting original alias premise. Initial original pairing/raw/fuel/separate capacities/no mutations remain explicit. Paired Evlis/application20/Eval22 callers for these tail failures and the other whole-interpreter duties above are still open. These proofs were aided by Muse Spark and Codex.

- **paired_print_object_head_source** — ANY finite ORIGINAL object head derives a target source with SAME requests/cost at any current paired heap and ANY incoming registers, constructing output registers. Atomic/empty names and arbitrary nested lists remain; no target source/run/DX agreement/stability/fitting alias premise.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedApplyPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_print_object_head_source
  ```

- **paired_raw_apply_print_original_head_dotted_host_limit_failure** — Original finite successful head/argument and cell fetches plus ANY current paired raw heap construct SAME complete Apply19 PRINT28 BOTH markers/dotted atomic tail host fault with actual mapped-environment registers. Both FULL raw head-fault states/exact counters/ordered I/O/frames/suspended contexts retained; no target source/run/DX agreement/fitting alias/future failure/successor state. Initial pairing/raw/source/fuel/separate capacities/no mutations explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedApplyPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_raw_apply_print_original_head_dotted_host_limit_failure
  ```

- **paired_raw_apply_print_original_head_cons_host_limit_failure** — Original finite successful head/argument and cell fetches plus ANY current paired raw heap construct SAME complete Apply19 PRINT28 BOTH markers/cell-tail nested atomic head host fault with actual mapped-environment registers. Both FULL raw head-fault states/exact counters/ordered I/O/frames/ANY further tail and suspended contexts retained; no target source/run/DX agreement/fitting alias/future failure/successor state. Initial pairing/raw/source/fuel/separate capacities/no mutations explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedApplyPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_raw_apply_print_original_head_cons_host_limit_failure
  ```

## Original Evlis application and ordinary Eval PRINT tail faults

These six execution theorems carry the source-generated successful PRINT head and actual dotted/cell-tail host faults through application20 and ordinary Eval22. The general application theorem retains ANY ordered READ/PRINT Evlis trace and BOTH original NIL/non-NIL markers, including exact CR/LF requests; it uses one explicit precise Evlis success IH. The QUOTE/NIL/alloc12 and ordinary Eval instances construct that child prefix themselves, with no child/head IH. All THREE full raw states, the current original pair/map, memory growth, consumed input, counters, combined effects and PRINT frames survive; collectors and every remaining caller stay suspended. The two result definitions specify these observations; they are contracts, not additional execution proofs. Initial original source/fields/pairing/raw/exact fuel/separate host capacities/no mutations remain explicit. This does not close the whole-interpreter requirements or change original typed PRINT aliases, mixed-GC outcomes, the initialized counterexample, or the refinement direction. These proofs were aided by Muse Spark and Codex.

- **paired_precise_application_print_dotted_tail_host_limit_failure** — Actual application20 constructs the SAME precise Evlis prefix with ANY ordered READ/PRINT events and BOTH original NIL/non-NIL markers, then full Apply19/PRINT28 with ANY finite ORIGINAL successful head and an atomic tail host limit fault. One explicit precise Evlis success IH; no second/head IH or future target source/run/failure/successor raw state. Actual dotted-tail contexts and all THREE full raw states, current original pair/map, memory growth, consumed input, exact counters, earlier I/O, combined effects and PRINT frames survive; all unexecuted collector/parent/object/list/decoder/return contexts stay suspended. Initial original source/fields/pairing/raw/fuel/separate capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedApplicationPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_application_print_dotted_tail_host_limit_failure
  ```

- **paired_precise_application_print_cons_tail_host_limit_failure** — Actual application20 constructs the SAME precise Evlis prefix with ANY ordered READ/PRINT events and BOTH original NIL/non-NIL markers, then full Apply19/PRINT28 with ANY finite ORIGINAL successful head and an atomic tail host limit fault. One explicit precise Evlis success IH; no second/head IH or future target source/run/failure/successor raw state. Actual cons-tail contexts and all THREE full raw states, current original pair/map, memory growth, consumed input, exact counters, earlier I/O, combined effects and PRINT frames survive; all unexecuted collector/parent/object/list/decoder/return contexts stay suspended. Initial original source/fields/pairing/raw/fuel/separate capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedApplicationPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_application_print_cons_tail_host_limit_failure
  ```

- **paired_precise_application_quote_print_dotted_tail_host_limit_failure** — Genuine ORIGINAL cell-valued QUOTE/NIL Evlis and alloc12 construct the four-tick prefix, then full application20/Apply19/PRINT28 with ANY finite ORIGINAL successful head and an atomic tail host limit fault. Neither child IH nor future target source/run/failure/successor raw state is supplied. Actual dotted-tail contexts and all THREE full raw states, current original pair/map, memory growth, consumed input, exact counters, earlier I/O, combined effects and PRINT frames survive; all unexecuted collector/parent/object/list/decoder/return contexts stay suspended. Initial original source/fields/pairing/raw/fuel/separate capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedQuoteApplicationPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_application_quote_print_dotted_tail_host_limit_failure
  ```

- **paired_precise_application_quote_print_cons_tail_host_limit_failure** — Genuine ORIGINAL cell-valued QUOTE/NIL Evlis and alloc12 construct the four-tick prefix, then full application20/Apply19/PRINT28 with ANY finite ORIGINAL successful head and an atomic tail host limit fault. Neither child IH nor future target source/run/failure/successor raw state is supplied. Actual cons-tail contexts and all THREE full raw states, current original pair/map, memory growth, consumed input, exact counters, earlier I/O, combined effects and PRINT frames survive; all unexecuted collector/parent/object/list/decoder/return contexts stay suspended. Initial original source/fields/pairing/raw/fuel/separate capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedQuoteApplicationPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_application_quote_print_cons_tail_host_limit_failure
  ```

- **paired_precise_ordinary_quote_print_dotted_tail_host_limit_failure** — Actual Eval22 tick/CAR-CDR/native21/dynamic11 increment and genuine ORIGINAL cell-valued QUOTE/NIL Evlis/alloc12 construct the five-tick prefix, then full application20/Apply19/PRINT28 with ANY finite ORIGINAL successful head and an atomic tail host limit fault. No child/head IH or future target source/run/failure/successor raw state. Actual dotted-tail contexts and all THREE full raw states, current original pair/map, memory growth, consumed input, exact counters, earlier I/O, combined effects and PRINT frames survive; all unexecuted collector/parent/object/list/decoder/return contexts stay suspended. Initial original source/fields/pairing/raw/fuel/separate capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedOrdinaryPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_ordinary_quote_print_dotted_tail_host_limit_failure
  ```

- **paired_precise_ordinary_quote_print_cons_tail_host_limit_failure** — Actual Eval22 tick/CAR-CDR/native21/dynamic11 increment and genuine ORIGINAL cell-valued QUOTE/NIL Evlis/alloc12 construct the five-tick prefix, then full application20/Apply19/PRINT28 with ANY finite ORIGINAL successful head and an atomic tail host limit fault. No child/head IH or future target source/run/failure/successor raw state. Actual cons-tail contexts and all THREE full raw states, current original pair/map, memory growth, consumed input, exact counters, earlier I/O, combined effects and PRINT frames survive; all unexecuted collector/parent/object/list/decoder/return contexts stay suspended. Initial original source/fields/pairing/raw/fuel/separate capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedOrdinaryPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_ordinary_quote_print_cons_tail_host_limit_failure
  ```

## Original Evlis and Evcon enclosing PRINT tail faults

These six execution theorems connect the original QUOTE/PRINT successful head and actual dotted/cons atomic-tail host faults to enclosing Evlis17 and guardless Evcon18. Direct Evlis head and Evcon predicate failures construct their children without child/head IH. The selected Evcon path constructs a SAME precise successful predicate with ANY ordered READ/PRINT trace, then re-fetches the CURRENT original clause and derives the selected failing body; only that successful predicate IH remains explicit. All THREE full raw PRINT states, current original pair/map, saved environment, memory growth, consumed input, exact counters, combined earlier effects and PRINT frames survive; every remaining tail/collector/branch/caller stays suspended. The shared result definition specifies observations and is not an extra execution proof. Initial original source/fields/pairing/raw/exact fuel/separate capacities/no mutations remain explicit. These results do not close arbitrary remaining recursive failures, original all18 correspondence, metadata, typed PRINT aliases, mixed-GC outcomes or actual initialization/host duties; the initialized counterexample and refinement direction remain unchanged. These proofs were aided by Muse Spark and Codex.

The Lean WASM semantic dependency is now preserved in the owner fork [jcguu95/iris-wasm-lean](https://github.com/jcguu95/iris-wasm-lean), forked from [elefthei/iris-wasm-lean](https://github.com/elefthei/iris-wasm-lean). Both Lake source records point to the owner fork at the same exact commit `cbda7a8c9fb39f89b1e3ddcff22400fde26fd1ad`; the other four pins and existing Lean 4.36.0 environment are unchanged. GitHub Actions is disabled on the fork. Fork creation and commit preservation do not prove semantic adequacy or the final interpreter theorem.

- **paired_precise_evlis_quote_print_dotted_tail_host_limit_failure** — Actual Evlis17 tick/current ORIGINAL argument fetch/hit6 constructs ordinary Eval22, genuine QUOTE/NIL/alloc12 and full PRINT with ANY finite ORIGINAL successful head before an atomic tail host limit fault. No child/head IH or future target source/run/failure/successor raw state; the remaining Evlis tail and allocation stay suspended. Actual dotted-tail contexts and all THREE full raw PRINT states, current original pair/map, memory growth, consumed input, exact wrapping counters, earlier I/O, combined effects and PRINT frames survive. Initial original source/fields/pairing/raw/exact fuel/separate host capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvlisPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_quote_print_dotted_tail_host_limit_failure
  ```

- **paired_precise_evlis_quote_print_cons_tail_host_limit_failure** — Actual Evlis17 tick/current ORIGINAL argument fetch/hit6 constructs ordinary Eval22, genuine QUOTE/NIL/alloc12 and full PRINT with ANY finite ORIGINAL successful head before an atomic tail host limit fault. No child/head IH or future target source/run/failure/successor raw state; the remaining Evlis tail and allocation stay suspended. Actual cons-tail contexts and all THREE full raw PRINT states, current original pair/map, memory growth, consumed input, exact wrapping counters, earlier I/O, combined effects and PRINT frames survive. Initial original source/fields/pairing/raw/exact fuel/separate host capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvlisPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_quote_print_cons_tail_host_limit_failure
  ```

- **paired_precise_evcon_predicate_quote_print_dotted_tail_host_limit_failure** — Actual guardless Evcon18 tick/current ORIGINAL clause/test fetches construct ordinary Eval22 predicate, genuine QUOTE/NIL/alloc12 and full PRINT with ANY finite ORIGINAL successful head before an atomic tail host limit fault. No child/head IH or future target source/run/failure/successor raw state; refetch, select, both branches and callers stay suspended. Actual dotted-tail contexts and all THREE full raw PRINT states, current original pair/map, memory growth, consumed input, exact wrapping counters, earlier I/O, combined effects and PRINT frames survive. Initial original source/fields/pairing/raw/exact fuel/separate host capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvconPredicatePrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evcon_predicate_quote_print_dotted_tail_host_limit_failure
  ```

- **paired_precise_evcon_predicate_quote_print_cons_tail_host_limit_failure** — Actual guardless Evcon18 tick/current ORIGINAL clause/test fetches construct ordinary Eval22 predicate, genuine QUOTE/NIL/alloc12 and full PRINT with ANY finite ORIGINAL successful head before an atomic tail host limit fault. No child/head IH or future target source/run/failure/successor raw state; refetch, select, both branches and callers stay suspended. Actual cons-tail contexts and all THREE full raw PRINT states, current original pair/map, memory growth, consumed input, exact wrapping counters, earlier I/O, combined effects and PRINT frames survive. Initial original source/fields/pairing/raw/exact fuel/separate host capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvconPredicatePrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evcon_predicate_quote_print_cons_tail_host_limit_failure
  ```

- **paired_precise_evcon_selected_quote_print_dotted_tail_host_limit_failure** — Actual guardless Evcon18 constructs a SAME precise successful predicate with ANY ordered READ/PRINT events, re-fetches CURRENT original clauses, executes hit7 and selected ordinary Eval22/QUOTE/NIL/alloc12/PRINT with ANY finite ORIGINAL successful head before an atomic tail host limit fault. One explicit predicate success IH; no failed-body/head IH or future target source/run/failure/successor raw state. Saved original environment/map continuity and current source fields remain explicit. Actual dotted-tail contexts and all THREE full raw PRINT states, current original pair/map, memory growth, consumed input, exact wrapping counters, earlier I/O, combined effects and PRINT frames survive. Initial original source/fields/pairing/raw/exact fuel/separate host capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvconSelectedPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evcon_selected_quote_print_dotted_tail_host_limit_failure
  ```

- **paired_precise_evcon_selected_quote_print_cons_tail_host_limit_failure** — Actual guardless Evcon18 constructs a SAME precise successful predicate with ANY ordered READ/PRINT events, re-fetches CURRENT original clauses, executes hit7 and selected ordinary Eval22/QUOTE/NIL/alloc12/PRINT with ANY finite ORIGINAL successful head before an atomic tail host limit fault. One explicit predicate success IH; no failed-body/head IH or future target source/run/failure/successor raw state. Saved original environment/map continuity and current source fields remain explicit. Actual cons-tail contexts and all THREE full raw PRINT states, current original pair/map, memory growth, consumed input, exact wrapping counters, earlier I/O, combined effects and PRINT frames survive. Initial original source/fields/pairing/raw/exact fuel/separate host capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvconSelectedPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evcon_selected_quote_print_cons_tail_host_limit_failure
  ```

## Full conditional and completed-head Evlis PRINT tail faults

These six execution theorems construct full Eval22/native21/dynamic11/COND18 callers and Evlis17 failures after an already completed arbitrary precise Eval head. The original guardless Evcon predicate and selected body faults are constructed inside actual COND label0/return/dynamic/native contexts. Selected Evcon retains ANY ordered successful predicate READ/PRINT trace and current clause refetch with one explicit predicate success IH. The Evlis tail result retains the completed head raw state and all THREE later PRINT raw states, BOTH saved-map stages, intermediate and current memory growth, consumed input, exact counters and combined earlier I/O; outer allocation and all unexecuted continuations stay suspended. That path uses one explicit successful Eval head IH, with no failed-tail/PRINT-head IH or future target execution/failure/state. The result definition is an observation contract, not an extra execution proof. Initial original source/fields/old-pointer/frontier/trace/pairing/raw/exact fuel/separate output-event capacities/no mutations remain explicit. These proofs do not close arbitrary deeper/mixed paths, remaining guards/import/mutation/host duties, original metadata/typed PRINT aliases/mixed-GC outcomes or full all18 initialization and success/failure correspondence. The initialized counterexample, refinement direction and preserved semantic fork are unchanged. These proofs were aided by Muse Spark and Codex.

- **paired_precise_conditional_predicate_quote_print_dotted_tail_host_limit_failure** — Full actual Eval22 tick/current ORIGINAL COND node/native21/dynamic11/hit3 constructs guardless Evcon18 predicate, genuine QUOTE/NIL/alloc12 and full PRINT with ANY finite ORIGINAL successful head before an atomic tail host fault. No Evcon/failed-body/PRINT-head IH or future target source/run/failure/successor state. All THREE raw PRINT states/maps/counters/earlier I/O survive; nested label0/return/dynamic/native callers stay suspended. Actual dotted-tail fault and all PRINT frames retained. Initial original source/fields/old pointers/frontier/trace/pairing/raw/exact fuel/separate output-event capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedConditionalPredicatePrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_conditional_predicate_quote_print_dotted_tail_host_limit_failure
  ```

- **paired_precise_conditional_predicate_quote_print_cons_tail_host_limit_failure** — Full actual Eval22 tick/current ORIGINAL COND node/native21/dynamic11/hit3 constructs guardless Evcon18 predicate, genuine QUOTE/NIL/alloc12 and full PRINT with ANY finite ORIGINAL successful head before an atomic tail host fault. No Evcon/failed-body/PRINT-head IH or future target source/run/failure/successor state. All THREE raw PRINT states/maps/counters/earlier I/O survive; nested label0/return/dynamic/native callers stay suspended. Actual cons-tail fault and all PRINT frames retained. Initial original source/fields/old pointers/frontier/trace/pairing/raw/exact fuel/separate output-event capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedConditionalPredicatePrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_conditional_predicate_quote_print_cons_tail_host_limit_failure
  ```

- **paired_precise_conditional_selected_quote_print_dotted_tail_host_limit_failure** — Full actual Eval22 tick/current ORIGINAL COND node/native21/dynamic11/hit3 constructs selected guardless Evcon18 with ANY ordered READ/PRINT successful predicate trace, CURRENT original clause refetch/hit7, genuine QUOTE/NIL/alloc12 and full PRINT with ANY finite ORIGINAL successful head before an atomic tail host fault. One explicit precise successful predicate IH, no Evcon/failed-body/PRINT-head IH or future target source/run/failure/successor state. All THREE raw PRINT states/current maps/saved environment/counters/combined earlier I/O survive; nested label0/return/dynamic/native callers stay suspended. Actual dotted-tail fault and all PRINT frames retained. Initial original source/fields/old pointers/frontier/trace/pairing/raw/exact fuel/separate output-event capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedConditionalSelectedPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_conditional_selected_quote_print_dotted_tail_host_limit_failure
  ```

- **paired_precise_conditional_selected_quote_print_cons_tail_host_limit_failure** — Full actual Eval22 tick/current ORIGINAL COND node/native21/dynamic11/hit3 constructs selected guardless Evcon18 with ANY ordered READ/PRINT successful predicate trace, CURRENT original clause refetch/hit7, genuine QUOTE/NIL/alloc12 and full PRINT with ANY finite ORIGINAL successful head before an atomic tail host fault. One explicit precise successful predicate IH, no Evcon/failed-body/PRINT-head IH or future target source/run/failure/successor state. All THREE raw PRINT states/current maps/saved environment/counters/combined earlier I/O survive; nested label0/return/dynamic/native callers stay suspended. Actual cons-tail fault and all PRINT frames retained. Initial original source/fields/old pointers/frontier/trace/pairing/raw/exact fuel/separate output-event capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedConditionalSelectedPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_conditional_selected_quote_print_cons_tail_host_limit_failure
  ```

- **paired_precise_evlis_completed_head_print_dotted_tail_host_limit_failure** — Evlis17 constructs a SAME precise successful Eval22 head with ANY ordered READ/PRINT events and current original heap/map, prepares the saved tail then constructs its genuine QUOTE/NIL/alloc12 and full PRINT with ANY finite ORIGINAL successful head before an atomic tail host fault. One explicit successful Eval head IH, no failed-tail/PRINT-head IH or future target source/run/failure/successor state. All FOUR full raw stores, BOTH saved-map stages, intermediate/current memory growth, earlier I/O, exact counters and consumed input survive; the remaining outer allocation and every caller stay suspended. Actual dotted-tail fault and all PRINT frames retained. Initial original source/fields/old pointers/frontier/trace/pairing/raw/exact fuel/separate output-event capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvlisTailPrintHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_completed_head_print_dotted_tail_host_limit_failure
  ```

- **paired_precise_evlis_completed_head_print_cons_tail_host_limit_failure** — Evlis17 constructs a SAME precise successful Eval22 head with ANY ordered READ/PRINT events and current original heap/map, prepares the saved tail then constructs its genuine QUOTE/NIL/alloc12 and full PRINT with ANY finite ORIGINAL successful head before an atomic tail host fault. One explicit successful Eval head IH, no failed-tail/PRINT-head IH or future target source/run/failure/successor state. All FOUR full raw stores, BOTH saved-map stages, intermediate/current memory growth, earlier I/O, exact counters and consumed input survive; the remaining outer allocation and every caller stay suspended. Actual cons-tail fault and all PRINT frames retained. Initial original source/fields/old pointers/frontier/trace/pairing/raw/exact fuel/separate output-event capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvlisTailPrintHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_completed_head_print_cons_tail_host_limit_failure
  ```

## Skipped Evcon and full COND PRINT tail faults

These four execution theorems construct the previously missing NIL-predicate branch: actual Evcon18 completes ANY precise successful predicate trace, re-fetches the CURRENT original clause tail, executes hit8 and recursive18, and constructs the original QUOTE/NIL/alloc12/PRINT successful head followed by dotted/cons atomic-tail host failure. Full Eval22/native21/dynamic11/COND18 wrappers retain all nested labels and returns. Only the successful predicate IH remains explicit; no failed-tail/PRINT-head IH or future target run/failure/state is assumed. All THREE raw PRINT states, current pairing, saved environment/map, memory growth, exact counters, consumed input and combined earlier I/O survive. No normal return is invented after failure. Source/fields/old-pointer/frontier/trace/pairing/raw/exact fuel/separate capacities/no mutations remain explicit. Arbitrary deeper/mixed recursion, original metadata/typed PRINT aliases/mixed-GC outcomes, remaining guards/import/mutations/admitted hosts and full all18 initialization and success/failure correspondence remain open. The initialized counterexample and refinement direction are preserved. These proofs were aided by Muse Spark and Codex.

- **paired_precise_evcon_skipped_quote_print_dotted_tail_host_limit_failure** — Actual guardless Evcon18 completes ANY precise successful NIL predicate trace, re-fetches the CURRENT original tail, executes hit8 and recursive18, then constructs genuine QUOTE/NIL/alloc12 and PRINT with ANY finite ORIGINAL successful head before a dotted atomic-tail host fault. Only the successful predicate IH is explicit; no failed-tail/PRINT-head IH or future target source/run/failure/state. All THREE raw PRINT states, saved maps/environment, exact counters, consumed input, ordered earlier I/O and every pending return survive. Initial original source/fields/old pointers/frontier/trace/pairing/raw/exact fuel/separate output-event capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvconSkippedPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evcon_skipped_quote_print_dotted_tail_host_limit_failure
  ```

- **paired_precise_evcon_skipped_quote_print_cons_tail_host_limit_failure** — Actual guardless Evcon18 completes ANY precise successful NIL predicate trace, re-fetches the CURRENT original tail, executes hit8 and recursive18, then constructs genuine QUOTE/NIL/alloc12 and PRINT with ANY finite ORIGINAL successful head before a cons atomic-tail host fault. Only the successful predicate IH is explicit; no failed-tail/PRINT-head IH or future target source/run/failure/state. All THREE raw PRINT states, saved maps/environment, exact counters, consumed input, ordered earlier I/O and every pending return survive. Initial original source/fields/old pointers/frontier/trace/pairing/raw/exact fuel/separate output-event capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedEvconSkippedPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evcon_skipped_quote_print_cons_tail_host_limit_failure
  ```

- **paired_precise_conditional_skipped_quote_print_dotted_tail_host_limit_failure** — Full actual Eval22 tick/current ORIGINAL COND node/native21/dynamic11/hit3 constructs the skipped Evcon and its tail fault in suspended label0/return/dynamic/native contexts. Actual guardless Evcon18 completes ANY precise successful NIL predicate trace, re-fetches the CURRENT original tail, executes hit8 and recursive18, then constructs genuine QUOTE/NIL/alloc12 and PRINT with ANY finite ORIGINAL successful head before a dotted atomic-tail host fault. Only the successful predicate IH is explicit; no failed-tail/PRINT-head IH or future target source/run/failure/state. All THREE raw PRINT states, saved maps/environment, exact counters, consumed input, ordered earlier I/O and every pending return survive. Initial original source/fields/old pointers/frontier/trace/pairing/raw/exact fuel/separate output-event capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedConditionalSkippedPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_conditional_skipped_quote_print_dotted_tail_host_limit_failure
  ```

- **paired_precise_conditional_skipped_quote_print_cons_tail_host_limit_failure** — Full actual Eval22 tick/current ORIGINAL COND node/native21/dynamic11/hit3 constructs the skipped Evcon and its tail fault in suspended label0/return/dynamic/native contexts. Actual guardless Evcon18 completes ANY precise successful NIL predicate trace, re-fetches the CURRENT original tail, executes hit8 and recursive18, then constructs genuine QUOTE/NIL/alloc12 and PRINT with ANY finite ORIGINAL successful head before a cons atomic-tail host fault. Only the successful predicate IH is explicit; no failed-tail/PRINT-head IH or future target source/run/failure/state. All THREE raw PRINT states, saved maps/environment, exact counters, consumed input, ordered earlier I/O and every pending return survive. Initial original source/fields/old pointers/frontier/trace/pairing/raw/exact fuel/separate output-event capacities/no mutations remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedConditionalSkippedPrintTailHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_conditional_skipped_quote_print_cons_tail_host_limit_failure
  ```

## Original READ success and Evlis PRINT tail faults

These three execution theorems construct full actual Eval22/native21/dynamic11/application20 success from genuine original QUOTE/NIL/alloc12, any finite ORIGINAL READ Apply19/native31 and the original collector16 result. Both precise successful child contracts and original NamedEvlisCost/NamedApplyCost source witnesses are built internally. The source PrimitiveSourceMetadata, protected atomic fields and original mixed collector result remain unchanged; initial source validity, old pointers, source collector/peak and heap-name capacities remain explicit. The Evlis17 specializations then construct the saved tail, genuine QUOTE/PRINT successful head and dotted/cons atomic-tail host failure. All FOUR full raw states, BOTH saved maps, intermediate memory growth, exact counters, consumed input/current names and ordered earlier I/O remain coupled to the completed READ head; outer allocations and all unexecuted returns stay suspended. The source collector derives its frontier and the named full Eval source derives its I/O trace, so neither is an extra premise. No successful-head/failed-tail/PRINT-head IH, future target run/state/failure or GC identity premise is assumed. The private named-source constructor is supporting source evidence, not an extra execution entry. Full all18/arbitrary fuel/remaining guards/import/mutations/signed host/metadata annotation completeness/mixed-GC/typed PRINT alias/actual initialization and original success-failure correspondence duties remain open. The initialized counterexample, original refinement direction and semantic fork are preserved. These proofs were aided by Muse Spark and Codex.

- **paired_precise_eval_original_read_quote_correct** — Full actual Eval22/native21/dynamic11/application20 constructs genuine original QUOTE/NIL/alloc12, any finite ORIGINAL READ Apply19/native31 and the ORIGINAL collector16 result/returns. NamedEvlisCost/NamedApplyCost and both successful precise children are constructed internally; no successful child IH, target run/state/failure or GC identity premise. Original PrimitiveSourceMetadata, protected atomic fields, mixed collector result, source validity/old pointers/peak and heap-name capacity duties remain explicit.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedOriginalReadEvlisTailPrintHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_eval_original_read_quote_correct
  ```

- **paired_precise_evlis_original_read_quote_head_print_dotted_tail_host_limit_failure** — Full actual Eval22/native21/dynamic11/application20 constructs genuine original QUOTE/NIL/alloc12, any finite ORIGINAL READ Apply19/native31 and the ORIGINAL collector16 result/returns. NamedEvlisCost/NamedApplyCost and both successful precise children are constructed internally; no successful child IH, target run/state/failure or GC identity premise. Original PrimitiveSourceMetadata, protected atomic fields, mixed collector result, source validity/old pointers/peak and heap-name capacity duties remain explicit. Evlis17 constructs this READ Eval22 head, then its saved tail, genuine original QUOTE/PRINT successful head and dotted atomic-tail host fault. All FOUR full raw states, BOTH saved maps, intermediate memory growth, current names, consumed input, exact counters and ordered earlier I/O remain coupled to the actual completed head. Collector source derives the frontier, and the named full Eval source derives its I/O trace; neither is an extra premise. No successful-head/failed-tail/PRINT-head IH or future target execution. Current tail/QUOTE/PRINT source, separate host capacities and no mutations remain explicit; outer allocations/returns stay suspended.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedOriginalReadEvlisTailPrintHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_original_read_quote_head_print_dotted_tail_host_limit_failure
  ```

- **paired_precise_evlis_original_read_quote_head_print_cons_tail_host_limit_failure** — Full actual Eval22/native21/dynamic11/application20 constructs genuine original QUOTE/NIL/alloc12, any finite ORIGINAL READ Apply19/native31 and the ORIGINAL collector16 result/returns. NamedEvlisCost/NamedApplyCost and both successful precise children are constructed internally; no successful child IH, target run/state/failure or GC identity premise. Original PrimitiveSourceMetadata, protected atomic fields, mixed collector result, source validity/old pointers/peak and heap-name capacity duties remain explicit. Evlis17 constructs this READ Eval22 head, then its saved tail, genuine original QUOTE/PRINT successful head and cons atomic-tail host fault. All FOUR full raw states, BOTH saved maps, intermediate memory growth, current names, consumed input, exact counters and ordered earlier I/O remain coupled to the actual completed head. Collector source derives the frontier, and the named full Eval source derives its I/O trace; neither is an extra premise. No successful-head/failed-tail/PRINT-head IH or future target execution. Current tail/QUOTE/PRINT source, separate host capacities and no mutations remain explicit; outer allocations/returns stay suspended.

  ```sh
  lean --run scripts/CheckProof.lean wasm-interpreter-proof SectorLispWasm.RepairedPairedOriginalReadEvlisTailPrintHostFailure SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_original_read_quote_head_print_cons_tail_host_limit_failure
  ```

## Original READ uniqueness and fixed-initial-field diagnostic

`SectorLispWasm.OriginalReadDeterminism` exports two source-only theorems:
`original_read_cost_deterministic` identifies the full returned ReaderState,
typed pointer, ordered BIOS events and exact tick cost for any two ReadCost
witnesses with the same start/context. `original_read_deterministic` identifies
the same state, pointer and events for the original AssemblyReader.Read relation,
deriving both cost witnesses internally. The mutual proof covers every original
reader/object/list constructor. No source metadata normalization or machine
execution is a premise.

`SectorLispWasm.OriginalFrozenReadEvalGap` exports
`FrozenInitialReadGap.all_original_read_then_no_eval`: for input
`(CAR (QUOTE A)) `, **every** original Read from the fixed InitialSource.reader
has **no** successful original Eval from its returned state/root, for any
primitive effects, environment, returned state/result/events. Private kernel
computations construct the real original ReadCost witness and four-node graph;
original READ uniqueness removes alternative READ witnesses. QUOTE/NIL/Evlis
and the argument allocation force CAR to fetch atom478 outside the initial
frozen partial field domain. This source theorem is independent of collector
choice because CAR cannot finish and outer collection is never reached.

The [runtime receipt](docs/wasm-original-read-field-gap-receipt.json) records
existing shipped-image execution, not a kernel BrowserRun theorem. It reports
31 READ ticks, seven Eval ticks and raw result65 without seeded memory or
mutations, on the exact 4603-byte RepairedImage. The original source-only
theorem is about a fixed initializer; it does not refute every source metadata
choice or refinement direction, and does not establish full interpreter
correctness. The remaining checklist is unchanged.

Pinned Lean4.36.0 checks (run on OD with the existing project dependencies):

```sh
lake env lean -j1 -DautoImplicit=false SectorLispWasm/OriginalReadDeterminism.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm/OriginalFrozenReadEvalGap.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm.lean
```

The strict serial-cache build additionally checks the imported declarations
with `#check` and `#print axioms`; only standard axioms are permitted.
Work aided by Muse Spark and Codex.

## Signed count mutation and actual event import

[SignedHostMutations](wasm-interpreter-proof/SectorLispWasm/SignedHostMutations.lean)
exports `SignedHost.mutation_outcome_matches`, `mutations_outcome_matches`,
`event_outcome_matches`, `event_call_execution` and `event_call_failed_execution`.
The first three prove exact signed/unsigned host outcome equality under the
concrete count bound; the last two construct actual typed Core import paths.
Arbitrary selected/skipped mutation lists, earlier writes and both memory/heap
faults are retained. Counts remain bounded by the accepted heap limit as an
explicit premise. Full interpreter count-bound derivation is still required.
[Scope and exact source](docs/wasm-signed-host-count.md).

```sh
lake env lean -j1 -DautoImplicit=false SectorLispWasm/SignedHostMutations.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm.lean
```

The OD serial-cache root build and five declaration/axiom audits pass with
standard axioms only. Work aided by Muse Spark and Codex.

## Signed count bounds at allocator and collector return

[SignedHostAllocCollect](wasm-interpreter-proof/SectorLispWasm/SignedHostAllocCollect.lean)
exports `SignedHost.allocation_event_outcome_matches` and
`SignedHost.collected_event_outcome_matches`. They derive the count bound from
the exact `fullAllocStore` count update/successful limit guard and from the
returned `CollectedState`, respectively. Complete signed event normal/fault
outcomes then match the existing host model for arbitrary ordered mutations.
No additional current-count bound, mutation success or future run is assumed.
Host count binding and accepted heap limit remain explicit. Arbitrary recursive
caller and failed-prefix bound propagation still require proof.

```sh
lake env lean -j1 -DautoImplicit=false SectorLispWasm/SignedHostAllocCollect.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm.lean
```

The OD serial-cache root build and both declaration/axiom audits verify the
new source with standard axioms only. Work aided by Muse Spark and Codex.

## Complete shipped count-writer scan

[CountGlobalWrites](wasm-interpreter-proof/SectorLispWasm/CountGlobalWrites.lean)
exports `count_writers` and `decoded_count_writers`. The recursive AST scan
includes every native body and all nested blocks, loops and both if branches;
its exact result is `[12,16]`. The second theorem uses the existing whole-image
decoder certificate. This is a full static write-site classification, not a
dynamic bound invariant or arbitrary host-change guarantee.

```sh
lake env lean -j1 -DautoImplicit=false SectorLispWasm/CountGlobalWrites.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm.lean
```

The current root build and four new count-state/write-site theorem audits
verify standard axioms only. Work aided by Muse Spark and Codex.

## Signed host global frames and initialization

[SignedHostGlobalFrame](wasm-interpreter-proof/SectorLispWasm/SignedHostGlobalFrame.lean)
exports `mutations_globals`, `event_globals` and
`initialized_event_outcome_matches`. The first two cover normal and failed
outcomes with no count/capacity premise. The constructor result uses the actual
restored state, accepted option bounds and concrete host count export address 1.
Dynamic count propagation and full interpreter requirements remain open.

```sh
lake env lean -j1 -DautoImplicit=false SectorLispWasm/SignedHostGlobalFrame.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm.lean
```

OD module/root checks and the three declaration/axiom audit must pass with
standard axioms only. Work aided by Muse Spark and Codex.

## Every browser outcome preserves globals

[BrowserHostGlobalFrame](wasm-interpreter-proof/SectorLispWasm/BrowserHostGlobalFrame.lean)
exports `browser_outcome_globals` for arbitrary computed import outcomes. All
five typed imports and all modeled normal/fault outcomes preserve the globals,
without count or capacity assumptions. Unsupported/malformed cases are absent,
not fabricated failures. This does not prove global count bounds or arbitrary
external host behavior.

```sh
lake env lean -j1 -DautoImplicit=false SectorLispWasm/BrowserHostGlobalFrame.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm.lean
```

The final OD root and four-declaration axiom audit must pass with standard
axioms only. Work aided by Muse Spark and Codex.

## Actual machine global-frame and update-path certificates

[GlobalFrameExecution](wasm-interpreter-proof/SectorLispWasm/GlobalFrameExecution.lean)
exports six theorems: normal host/terminal fault global frames, Core/browser
single-step update classification, and exact in-bounds global-write paths for
arbitrary actual finite prefixes and host-failed executions. Native contexts,
memory growth/writes, invocation and trap-producing operations are included.
The path certificate does not yet prove reachable writer identity or numerical
count/saved-mark bounds; original interpreter requirements remain open.

```sh
lake env lean -j1 -DautoImplicit=false SectorLispWasm/GlobalFrameExecution.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm.lean
```

The OD current module/root and six-declaration audit must pass with standard
axioms only. Work aided by Muse Spark and Codex.

## Real prefix closure preservation and native table provenance

[StoreFunctionFrames](wasm-interpreter-proof/SectorLispWasm/StoreFunctionFrames.lean)
exports six complete-closure frame results for computed outcomes, Core/browser
steps, arbitrary real finite prefixes, terminal faults and full host-failed
executions. [ReachableNativeWriters](wasm-interpreter-proof/SectorLispWasm/ReachableNativeWriters.lean)
exports six results: complete allocated count-writer/instance scans, transport
through all actual restored-constructor prefixes, and concrete writing-closure
address/exact-instance lookup consequences. No count/capacity or source-success
premise is introduced. Active code origin and count/saved-mark bounds remain
separate open duties; arbitrary initial code is not certified as module code.

```sh
lake env lean -j1 -DautoImplicit=false SectorLispWasm/StoreFunctionFrames.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm/ReachableNativeWriters.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm.lean
```

OD current modules/root and twelve-declaration audit must pass with standard
axioms only. Work aided by Muse Spark and Codex.

## Complete native caller graph and empty-table execution

[NativeCallerGraph](wasm-interpreter-proof/SectorLispWasm/NativeCallerGraph.lean)
exports six complete allocated-body/direct-call/indirect-site graph results and
transport through every actual restored-constructor prefix. Direct collect
callers are exactly20; allocator callers14/15/17/19/30; indirect site22.
[StoreTableFrames](wasm-interpreter-proof/SectorLispWasm/StoreTableFrames.lean)
exports ten table frames, exact empty-table lookup results and actual indirect
missing-address trap reductions for every actual prefix and arbitrary frame.
No source-success/count/capacity or frame-instance premise is introduced.
Active code provenance/count/saved-mark bounds remain open; the foundation's
both growth branches must be handled. Original full requirements are retained.

```sh
lake env lean -j1 -DautoImplicit=false SectorLispWasm/NativeCallerGraph.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm/StoreTableFrames.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm.lean
```

OD current modules/root and sixteen-declaration audit must pass with standard
axioms only. Work aided by Muse Spark and Codex.

## Exact current/nested frame instances

[CallFrameInstances](wasm-interpreter-proof/SectorLispWasm/CallFrameInstances.lean)
exports seven results for append decomposition, current Core frame instances,
pure/Core nested frames, real browser steps/prefixes and actual initialized-call
prefixes. Native invocation uses actual fixed closures; typed host resumption
uses `of_to_val` and exact saved-context replacement. Both memory.grow branches
are included. Caller initialization is explicit; no count/capacity, callee
success or future-run premise is introduced. Active native instruction owner
and numerical saved-mark/count bounds remain separate open duties.

```sh
lake env lean -j1 -DautoImplicit=false SectorLispWasm/CallFrameInstances.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm.lean
```

The final OD root and twenty-three-declaration call/table/frame audit must pass
with standard axioms only. Work aided by Muse Spark and Codex.

## Actual native origins, collector arguments and seeded count writes

The actual execution-origin chain now includes CollectCallScopes6,
CollectCallerBridge6, CollectInvokeOwners10, CollectInvokeLeaf2 and
SeededCountWrite3 (27 new public declarations). The current root and the
[93-entry audit](wasm-interpreter-proof/Audit/ExecutionOrigins.lean) pass strict
Lean4.36.0 with standard axioms and no warnings/errors/sorry. Earlier historical
entry/count-write modules are dependencies retained in the combined audit.

[Collector origins](docs/wasm-collect-invoke-origin.md) retain the same actual
collector record, prior native caller20 entry/stateful scope and exact parent
source/result/argument slice. [Seeded count-write/H06 acceptance](docs/wasm-seeded-count-write.md)
retains arbitrary initial globals/memory, all active origins and the same direct
count-write opcode/native entry12/16 with actual chronological parent history.
No numerical count/capacity, successful-callee or future-run premise is added;
both memory.grow alternatives and exact typed host resumptions are covered.
H06's native-address/opcode-origin obligation is met. Temporal application20
local3/marks, numeric bounds and the full original source theorem remain open.

Run from wasm-interpreter-proof on OD with the pinned existing toolchain and
dependencies; do not install or build Lean on a local workstation:

```sh
lake env lean -j1 -DautoImplicit=false SectorLispWasm/CollectCallScopes.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm/CollectCallerBridge.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm/CollectInvokeOwners.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm/CollectInvokeLeaf.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm/SeededCountWrite.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm.lean
lake env lean -j1 -DautoImplicit=false Audit/ExecutionOrigins.lean
```

Exact source declarations and standard-axiom reports are in the linked public
audit. Source support, strict verification, branch delivery and upstream
acceptance remain separate evidence. Work aided by Muse Spark and Codex.

## Actual application20 local3 prerequisites

[Application mark milestones](docs/wasm-application-mark.md) separate three
verified prerequisites from four remaining H07 history/argument/order/bound
obligations. NativeLocalSlots10, ApplicationMarkOrigins2 and ApplicationMarkSave5
add17 public declarations. Their formal modules/current root and the public
110-entry execution-origin audit pass strict Lean4.36.0 with standard axioms and
no warnings/errors/sorry. Actual native20 entry supplies its frame and body;
the finite hit/read/save prefix preserves the store and records hit4. Every
specified real suffix starting at that saved configuration retains local3.
H07 remains open; the recorded proof below now establishes parent-journal
save-step association. Actual argument identification and nested mark bounds
remain open.

Run on OD with the existing pinned environment:

```sh
lake env lean -j1 -DautoImplicit=false SectorLispWasm/NativeLocalSlots.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm/ApplicationMarkOrigins.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm/ApplicationMarkSave.lean
lake env lean -j1 -DautoImplicit=false SectorLispWasm.lean
lake env lean -j1 -DautoImplicit=false Audit/ExecutionOrigins.lean
```

Work aided by Muse Spark and Codex.


## Mandatory saves in actual caller20 scope histories

[ApplicationPreambleRead](wasm-interpreter-proof/SectorLispWasm/ApplicationPreambleRead.lean)
and [ApplicationPreambleHistory](wasm-interpreter-proof/SectorLispWasm/ApplicationPreambleHistory.lean)
add11 audited theorems. Actual getGlobal1 reductions supply their successful lookup;
a specified actual caller20 scope run reaching collect16 supplies its real save
prefix, exact action split and saved local3 at the observed slice. Native entry
provides the frame and slot. The same owned collector retains its entry record,
parent CoreSlice and supplied scope history. No global-presence, child-success
or numeric-bound premise is added; later memory.grow alternatives remain intact.

The two modules pass strict Lean4.36.0 with no errors, warnings or sorry and only
propext/Classical.choice/Quot.sound. Their11 entries are exposed in
[ApplicationSaveHistory](wasm-interpreter-proof/Audit/ApplicationSaveHistory.lean).
The integrated current root and both public audits (11+110 entries) pass
strict OD checking with no errors, warnings or sorry and only standard axioms.
The recorded-history proof below now verifies M4's parent-journal save embedding.
M5 arguments, M6 nested order and M7 numeric bounds remain open. H07 and33 original leaves stay open; see the
[precise milestone scope](docs/wasm-application-mark.md).

Validation uses the existing official Lean4.36.0 binary directly on OD, with
`-j1 -DautoImplicit=false` and the five fixed dependency pins. Source-matched
historical caches are reused only with verified receipts; unknown jobs are not
replayed. Personal GitHub CI remains disabled.

Work aided by Muse Spark and Codex.


## Recorded save in the SAME observed collector journal

[Recorded application save](docs/wasm-recorded-application-save.md) verifies M4.
JournalScopeHistory15, ApplicationRecordedSave3 and RecordedCollectSave3 add21
audited entries. Every specified observed collect16 in the original actual
initial-call journal has its SAME prior caller20 entry, actual setLocal3 parent
step/CoreSlice, chronological `[callerEntry,saveRecord,collectorRecord]` sublist,
projected scope prefix/suffix and saved local3 at the innermost collector caller.
The exported variant derives the initial-index restriction from an actual
allocated descriptor. No new seed bound, global-presence, child-success or
collector-success premise is supplied; both memory.grow alternatives remain.

The three modules/current root and public
[RecordedApplicationHistory](wasm-interpreter-proof/Audit/RecordedApplicationHistory.lean)
with21 entries pass strict official Lean4.36.0 on OD, with standard axioms and no
warnings/errors/sorry. The previous11+110 public entries remain checked. Exact
source/output receipts and failed drafts are retained privately; no UNKNOWN job
is replayed and no dependency, runtime, main or personal CI policy is changed.

M1–M4 are verified; M5 actual arguments, M6 nested order and M7 numeric bounds
remain open. H07 stays open and33 original leaves remain. The original unbounded
seed, frozen READ/ReadFields, old metadata/raw PRINT, all18 source cases and
allowed mixed-GC/success/failure/host scope remain in the native Goal.

Work aided by Muse Spark and Codex.


## Actual collector-read prerequisites

[Actual collector reads](docs/wasm-collector-read-history.md) add 16 audited entries:
CollectorLocalRead10 and CollectorReadHistory6. Actual getLocal reductions supply
lookup values for arbitrary indices and constant prefixes, preserving the exact
store/frame/suffix. The same three parent records supply read3/read5/call16
projections and an actual projected prefix/suffix; each read has its exact parent
leaf. The real post-save application suffix has its entire free16 prefix and
final read marker as an invariant base.

The prefix theorem explicitly assumes that read3 start and at least three actual
records. It does not yet derive the start from the whole saved suffix or identify
the same observed collector at the suffix endpoint. M5 remains open; M1–M4 stay
verified and H07/M5–M7/all33 original leaves remain open with full original scope.

Both modules, current root and public
[CollectorReadHistory](wasm-interpreter-proof/Audit/CollectorReadHistory.lean)16
plus prior21+11+110 entries pass strict official Lean4.36.0 on OD: standard axioms
and no warnings/errors/sorry. Exact receipts/failed drafts are retained. No new
seed bound, initial local-presence, future child-success or grow-determinism
premise is supplied. Explicit prefix scope above is retained; no UNKNOWN replay,
dependency/main/runtime/CI change occurs.

Work aided by Muse Spark and Codex.


## Actual application child history

[Actual application child history](docs/wasm-application-child-history.md) adds19
audited entries: ApplicationChildBarrier8, ApplicationCallPhases4,
ApplicationEvlisHistory5 and RecordedApplicationEvlis2. Actual Core/typed-host
child boundaries retain the passive caller suffix and SAME parent projection.
Actual call/invoke phases derive the precise native child, with explicit primitive
closure/binding/input-length premises. Kernel-checked allocated17/19 closures
and the initialized instance discharge those premises at the real Evlis prefix.

Every specified observed collect16 now has a chronological
`[caller20Record,saveRecord,evlis17Record,collector16Record]` sublist in the SAME
original initialized-call journal. M4's real saved suffix supplies the mandatory
four actual Evlis records and remaining ProjectedRun to the SAME owned collector.
No record-count, initial local-slot/value, future-child-success or numeric-seed
premise is added. The generic index≠16 restriction remains explicit; the exported
variant derives it from the actual allocated descriptor. Both growth outcomes
and arbitrary initial globals/memory are preserved.

The four modules, integrated root and public
[ApplicationChildHistory](wasm-interpreter-proof/Audit/ApplicationChildHistory.lean)19
plus previous16+21+11+110 entries pass strict official Lean4.36.0 on OD, with
standard axioms and no warnings/errors/sorry. Exact sources/outputs, failed
variants and receipts are retained privately. M5 still needs both child
completions, set4, Apply19, set5 and the actual collector argument history.
M1–M4 stay verified; H07/M5–M7/all33 original leaves remain open with the complete
original scope. No UNKNOWN replay, runtime, main, dependency or CI change.

Work aided by Muse Spark and Codex.


## Actual Evlis completion and setLocal4 history

[Application result history](docs/wasm-application-result-history.md) adds24
entries: ApplicationChildExit5, ApplicationTrapHistory7, ApplicationChildReturn3,
CollectorLocalWrite5, ApplicationEvlisResult2 and RecordedApplicationResult2.
Every specified observed collect16 in the SAME original initialized-call journal
now retains chronological caller20/save/Evlis17/completion/set4/collector16
records. The completion and set4 are actual parent steps, with exact completion
embedding/write projection, real stored local4, Apply start and remaining owned
ProjectedRun. M4 savedlocal3 and the innermost collector CoreSlice remain.

Actual child and parent prefixes retain the SAME parent records. Complete trap
propagation excludes the specified endpoint, so actual arity1 child result is
derived without a successful-child premise. Every actual setLocal derives its
slot bound; no initial-slot/value or numerical seed premise is introduced.
Generic index≠16 remains explicit and the exported variant derives it from the
actual allocated descriptor. Arbitrary initial globals/memory and all actual
Core/typed-host prefixes/both growth outcomes remain.

The six modules, current root and public24+19+16+21+11+110 entries pass strict
OD Lean4.36.0, standard axioms/no warnings/errors/sorry. Exact sources/outputs,
failed variants and receipts remain private. M5 still requires actual Apply
reads/call/entry/completion, set5 and collector arguments. M1–M4 stay verified;
H07/M5–M7/all33 original leaves remain open with full original scope. No external
UNKNOWN replay, runtime, dependency, main or personal CI change.

Work aided by Muse Spark and Codex.


## Current collector-argument acceptance

[The actual collector arguments](docs/wasm-collector-arguments.md) now verify M5.
For every specified observed collect16 in the SAME original initialized-call
JournalRun, its exact two-argument embedding uses the saved pre-Evlis global1
count and the actual Apply result. Original chronological caller/save/Apply
completion/set5/read3/read5/call16/collector parent records, exact projections
and both caller slots are retained. The actual allocated collector has two
inputs, six locals and one result. Its empty passive suffix excludes another
later direct16 in the same scope, including unrelated nested collectors.

Nine modules add15 strict entries; current root/new15+previous201 audit targets
are verified with exact source/output hashes on OD Lean4.36.0. M1–M5 are now
verified; M6 nested active-mark order and M7 numerical bounds remain open.
H07 and all33 original leaves remain open. No initial-slot/count/seed/future
child-success premise or growth determinism was introduced. Earlier M5-open
progress notes above are historical milestones superseded by this acceptance.

Work aided by Muse Spark and Codex.

Public theorem audit: [CollectorArguments](wasm-interpreter-proof/Audit/CollectorArguments.lean).
Run its existing project theorem check with the pinned Lean4.36.0 environment.
The current integrated total is216 public entries; no personal GitHub CI added.


## Current active-mark temporal provenance

[Active nested marks](docs/wasm-active-mark-origins.md) now add14 audited entries.
EVERY actual native20 prefix is pre-save or contains its real five-step save
and preserved current local3, without a future collector or child-success
premise. Every active descendant at any specified prefix of the SAME original
M4 saved suffix has its entry and complete current trace within those post-save
parent records. Original chronological caller20/outerSave/childEntry/outerCollect
records, actual parent steps and exact collector scope are retained. Active
child20 frames are pre-save or have original outerSave/childEntry/childSave
chronology, actual global1/save embedding and preserved current mark.

This proves temporal provenance, not numerical mark order or bounds. M1–M5
remain verified; M6/M7/H07/all33 original leaves stay open. Strict current root,
new14 and previous216 related entries pass OD Lean4.36.0 with exact source/output
hashes and standard axioms. All initial seeds, actual Core/typed-host prefixes,
both growth outcomes and the full original source scope remain.

Work aided by Muse Spark and Codex.

Public theorem check: [ActiveMarkOrigins](wasm-interpreter-proof/Audit/ActiveMarkOrigins.lean),14 new entries and230 related entries in the current strict OD integration.
