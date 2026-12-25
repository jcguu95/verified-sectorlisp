# Original Sector Lisp interpreter, written in 8086

[All progress trees](README.md) · [Project README](../README.md)

Complete usable interpreter refinement is not established. The legacy central theorem assumes an impossible global PRINT firmware environment; its conditional proof cannot establish an actual interpreter execution. The original implementation is [jart/sectorlisp](https://github.com/jart/sectorlisp).

- [x] Fix the concrete implementation being proved.
  - [x] Pin the [original assembly source](https://github.com/jart/sectorlisp/blob/162c845c1dc3d0ac445951b6ef5af9f660682143/sectorlisp.S) and build configuration.
  - [x] Assemble/link it to the exact binary represented by [Binary.bytes](../SectorLisp/X86/Binary.lean#L9).
  - [x] Check the fixed 512-byte length — [Binary.size](../SectorLisp/X86/Binary.lean#L66).
- [ ] Establish usable concrete-machine refinement; retain the local results below.
  - [x] State/heap representation — [RuntimeEvalRep](../SectorLisp/X86/RuntimeEvalRep.lean#L15).
  - [x] GC copy/movement and legal resource-bounded execution — [gc_collection_lisp_refines_budget](../SectorLisp/X86/GcCollectionBudget.lean#L23) and [runtime_collection_rep](../SectorLisp/X86/RuntimeGcRep.lean#L33).
  - [x] Ordered BIOS input/output execution — [BiosExecution](../SectorLisp/X86/BiosExecution.lean#L84). READ includes input consumption and echo; PRINT includes output requests, not a proof of a physical keyboard or display.
  - [ ] Establish usable reader/evaluator recursive machine duties — [runtime_eval_budget_reader_closed_first_return_refines](../SectorLisp/X86/RuntimeBudgetReaderClosedFirstReturnRefinement.lean#L12).
- [ ] Establish usable central routine-entry refinement results. The linked legacy statements depend on the impossible firmware premise.
  - [ ] Eval — [runtime_eval_budget_semantic_first_return_refines](../SectorLisp/X86/RuntimeBudgetSemanticFirstReturnRefinement.lean#L17).
  - [ ] Evlis — [runtime_evlis_budget_semantic_first_return_refines](../SectorLisp/X86/RuntimeBudgetSemanticFirstReturnRefinement.lean#L34).
  - [ ] Evcon — [runtime_evcon_budget_semantic_first_return_refines](../SectorLisp/X86/RuntimeBudgetSemanticFirstReturnRefinement.lean#L51).
  - [ ] Apply, including primitives — [runtime_apply_budget_semantic_first_return_refines](../SectorLisp/X86/RuntimeBudgetSemanticFirstReturnRefinement.lean#L68).
  - [ ] Relate actual first-return observations to the same semantic result/state/events — [runtime_eval_budget_observed_semantic_refines](../SectorLisp/X86/RuntimeBudgetSemanticFirstReturnRefinement.lean#L87).

At the Eval theorem’s signature, `ReaderFirmwareEnvironment`, `PrintObservedFirmwareEnvironment` and `RuntimeEvalBudget` are explicit premises. The conclusion combines first-return execution, observed behavior and the car-first evaluation relation for the same result, state and ordered events. The result is a pointer to a represented Lisp value. This scope excludes the entire boot process, arbitrary-input termination and physical-firmware correctness.

The kernel-checked [firmware counterstate](../SectorLisp/X86/FirmwareCounterstateKernelCheck.lean) proves `¬ PrintFirmwareEnvironment` and `¬ PrintObservedFirmwareEnvironment`. This is a defect in our contract and completion claim, not a counterexample to Lean consistency or to every local instruction/GC/reader proof.

A separate [scoped original-interpreter entry](../SectorLisp/X86/AdmittedCompleteOriginalKernelCheck.lean) uses explicit BIOS compatibility, guarded availability, initial representation and finite resource hypotheses. Its current source build passed on remote host with Lean 4.35.0-rc3. This conditional result does not establish a concrete physical-firmware instance or complete usable correctness.

The counterstate and separate scoped entry commands are listed in [audit.md](../audit.md#original-8086-interpreter-proofs).
