# Original Sector Lisp interpreter, written in 8086

[All progress trees](README.md) · [Project README](../README.md)

Full unannotated resource/failure coverage and arbitrary physical BIOS refinement are not established. The legacy central theorem assumes an impossible global PRINT firmware environment and remains withdrawn. A separate resource-bounded entry now constructs firmware transport and availability for an explicit initialized keyboard and IRET-only PRINT profile. The original implementation is [jart/sectorlisp](https://github.com/jart/sectorlisp).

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

- [x] Construct the guarded original firmware profile and its main entries.
  - [x] Compare the actual25-step keyboard body with ANY first-outer-IRET path, retaining all AF choices — [first_iret_comparison](../SectorLisp/X86/KeyboardSiteTraceKernelCheck.lean) and [original_any_body_effects](../SectorLisp/X86/KeyboardAnyBodyKernelCheck.lean).
  - [x] Preserve the whole remaining RAM queue and private cursor across every admitted keyboard call — [any_keyboard_call](../SectorLisp/X86/KeyboardAnyCallKernelCheck.lean).
  - [x] Construct CPU/service transport over the SAME admitted traces, with the existing IRET-only PRINT profile — [original_transport](../SectorLisp/X86/OriginalFirmwareTransportKernelCheck.lean).
  - [x] Construct both guarded keyboard and teletype availability interfaces — [availability](../SectorLisp/X86/OriginalFirmwareTransportKernelCheck.lean).
  - [x] Construct fixed interpreter code and the initialized profile with a nonempty compatible queue — [nonempty_compatible](../SectorLisp/X86/OriginalFirmwareInhabitedKernelCheck.lean). This checks firmware nonvacuity, not arbitrary Eval budget existence.
  - [x] Instantiate the fixed-binary Eval execution and every-actual-first-return theorems — [main entries](../SectorLisp/X86/OriginalMainFirmwareKernelCheck.lean).
  - [x] Construct one common source/machine pair satisfying all four readable main hypotheses, and apply that main to derive actual Eval execution — [joint_hypotheses and actual_eval_execution](../SectorLisp/X86/OriginalInterpreterEntryWitness.lean). The witness evaluates NIL at IP409/BX2 with the original name records and a nonempty keyboard queue; it checks joint inhabitability, not all-program completeness.

These new entries retain explicit initial physical/RAM compatibility, machine representation, recursive invariant and finite resource budget. They do not use the impossible global PRINT environment, assert arbitrary physical BIOS behavior or establish unannotated resource/failure coverage. Verify the exact commands in [audit.md](../audit.md#original-8086-constructed-firmware-and-main-entries).
