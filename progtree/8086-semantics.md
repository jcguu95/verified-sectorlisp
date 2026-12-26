# 8086 machine execution

[All progress trees](README.md) · [Project README](../README.md)

The proofs use two connected module families:

- `SectorLisp.Intel8086` provides instruction decoding, fetch, bus and interrupt
  control. Its [state module](../SectorLisp/Intel8086/State.lean#L1) imports
  `SectorLisp.X86.ByteAlu`, and
  [`ArchitecturalState`](../SectorLisp/Intel8086/State.lean#L13) is an alias for
  `SectorLisp.X86.State`.
- `SectorLisp.X86` provides the architectural state, original interpreter bytes,
  concrete Lisp runtime proofs and BIOS observations.
  [`ArchitectureCore`](../SectorLisp/X86/ArchitectureCore.lean#L1) imports
  `FixedRuntimeSites` and `InterruptData`; its
  [`Steps`](../SectorLisp/X86/ArchitectureCore.lean#L38) relation adds interrupt
  entry and IRET to the runtime instruction semantics.

## Execution relations at the theorem entries

- [`compiler_correct`](../sLispCompiler/SlispCompiler/Correctness/CompilerCorrect.lean#L175)
  uses [`ExecutesCompiledProgram`](../sLispCompiler/SlispCompiler/Correctness/CompilerCorrect.lean#L74):
  `Intel8086.RunControl.Steps` and `X86.ArchitectureCore.Steps` share one final
  machine. Its [`ProducesExpectedIO`](../sLispCompiler/SlispCompiler/Correctness/CompilerCorrect.lean#L92)
  supplies the BIOS execution and ordered observations.
- [`original_interpreter_eval_correct`](../SectorLisp/X86/OriginalInterpreterEvalCorrect.lean#L122)
  uses [`ExecutesEval`](../SectorLisp/X86/OriginalInterpreterEvalCorrect.lean#L54):
  the loaded fixed interpreter, finite execution in the specified BIOS model to
  the first return, and `X86.ArchitectureCore.Steps`.
- [`original_interpreter_gc_correct`](../SectorLisp/X86/OriginalInterpreterGcCorrect.lean#L151)
  uses [`ExecutesGC`](../SectorLisp/X86/OriginalInterpreterGcCorrect.lean#L55):
  the finite `X86.Steps` relation for the original collector.

Each entry states its own representation, memory, resource and firmware
conditions. Follow the [compiler](compiler-8086.md) and
[original-interpreter](interpreter-8086.md) proof trees for those contracts.

## Model components

- [x] Represent architectural state.
  - [x] Registers, segments, flags, instruction pointer and memory — [State](../SectorLisp/X86/State.lean#L33).
  - [x] Segmented addresses and byte/word memory operations — [physical](../SectorLisp/X86/State.lean#L41), [read16](../SectorLisp/X86/State.lean#L44), [write16](../SectorLisp/X86/State.lean#L52).
  - [x] Extended machine inputs, prefetch and interrupt state — [Machine](../SectorLisp/Intel8086/State.lean#L67).
- [x] Decode and execute instructions in the model.
  - [x] Byte/word parsing and operands — [byte parser](../SectorLisp/Intel8086/Decode.lean#L14) and [modRM](../SectorLisp/Intel8086/Decode.lean#L55).
  - [x] Fetch-to-execution relation — [Execute](../SectorLisp/Intel8086/FetchInstructionExecution.lean#L24).
  - [x] Branches, calls and returns — [conditionHolds](../SectorLisp/Intel8086/ControlFlow.lean#L9), [callNearData](../SectorLisp/Intel8086/ControlFlow.lean#L59), [returnNearData](../SectorLisp/Intel8086/ControlFlow.lean#L76).
- [x] Model interrupt entry and observable BIOS services.
  - [x] Stack/vector entry and IRET — [enterData](../SectorLisp/Intel8086/InterruptEntry.lean#L20) and [iretData](../SectorLisp/Intel8086/InterruptEntry.lean#L42).
  - [x] Legal machine execution with ordered events — [BiosExecution](../SectorLisp/X86/BiosExecution.lean#L84).
  - [x] Input/output observation — [observeBiosEvent](../SectorLisp/X86/BiosExecution.lean#L56) and [bios_execution_observed](../SectorLisp/X86/BiosExecution.lean#L103).
- [x] Use the model for concrete runtime code.
  - [x] Original interpreter bytes — [Binary.bytes](../SectorLisp/X86/Binary.lean#L9).
  - [x] Loaded runtime and collection instructions — [gc_enter_runtime_car](../SectorLisp/X86/RuntimeGc.lean#L135).
  - [x] Connect machine state to Lisp state — [RuntimeEvalRep](../SectorLisp/X86/RuntimeEvalRep.lean#L15).
