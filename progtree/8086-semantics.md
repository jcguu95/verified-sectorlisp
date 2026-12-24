# 8086 machine execution

[All progress trees](README.md) · [Project README](../README.md)

Completed model branch used by the 8086 proofs. The runtime is concrete code and state interpreted by machine semantics.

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

The implementation proofs retain representation, memory, resource and firmware contracts. This model and those proofs do not establish every aspect of physical hardware or the entire boot process.
