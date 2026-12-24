# Original Sector Lisp interpreter, written in 8086

[All progress trees](README.md) · [Project README](../README.md)

Completed interpreter refinement within explicit finite-evaluation, representation, resource and BIOS assumptions. The original implementation is [jart/sectorlisp](https://github.com/jart/sectorlisp).

- [x] Fix the concrete implementation being proved.
  - [x] Pin the [original assembly source](https://github.com/jart/sectorlisp/blob/162c845c1dc3d0ac445951b6ef5af9f660682143/sectorlisp.S) and build configuration.
  - [x] Assemble/link it to the exact binary represented by [Binary.bytes](../SectorLisp/X86/Binary.lean#L9).
  - [x] Check the fixed 512-byte length — [Binary.size](../SectorLisp/X86/Binary.lean#L66).
- [x] Relate concrete machine execution to Lisp behavior.
  - [x] State/heap representation — [RuntimeEvalRep](../SectorLisp/X86/RuntimeEvalRep.lean#L15).
  - [x] GC copy/movement and legal resource-bounded execution — [gc_collection_lisp_refines_budget](../SectorLisp/X86/GcCollectionBudget.lean#L23) and [runtime_collection_rep](../SectorLisp/X86/RuntimeGcRep.lean#L33).
  - [x] Ordered BIOS input/output execution — [BiosExecution](../SectorLisp/X86/BiosExecution.lean#L84). READ includes input consumption and echo; PRINT includes output requests, not a proof of a physical keyboard or display.
  - [x] Close reader/evaluator recursive machine duties — [runtime_eval_budget_reader_closed_first_return_refines](../SectorLisp/X86/RuntimeBudgetReaderClosedFirstReturnRefinement.lean#L12).
- [x] Prove the central routine-entry refinement results.
  - [x] Eval — [runtime_eval_budget_semantic_first_return_refines](../SectorLisp/X86/RuntimeBudgetSemanticFirstReturnRefinement.lean#L17).
  - [x] Evlis — [runtime_evlis_budget_semantic_first_return_refines](../SectorLisp/X86/RuntimeBudgetSemanticFirstReturnRefinement.lean#L34).
  - [x] Evcon — [runtime_evcon_budget_semantic_first_return_refines](../SectorLisp/X86/RuntimeBudgetSemanticFirstReturnRefinement.lean#L51).
  - [x] Apply, including primitives — [runtime_apply_budget_semantic_first_return_refines](../SectorLisp/X86/RuntimeBudgetSemanticFirstReturnRefinement.lean#L68).
  - [x] Relate actual first-return observations to the same semantic result/state/events — [runtime_eval_budget_observed_semantic_refines](../SectorLisp/X86/RuntimeBudgetSemanticFirstReturnRefinement.lean#L87).

At the Eval theorem’s signature, `ReaderFirmwareEnvironment`, `PrintObservedFirmwareEnvironment` and `RuntimeEvalBudget` are explicit premises. The conclusion combines first-return execution, observed behavior and the car-first evaluation relation for the same result, state and ordered events. The result is a pointer to a represented Lisp value. This scope excludes the entire boot process, arbitrary-input termination and physical-firmware correctness.
