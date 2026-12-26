# Original Sector Lisp interpreter, written in 8086

[All progress trees](README.md) · [Project README](../README.md)

## Current proof entries

- [x] **Eval correctness** — [`original_interpreter_eval_correct`](../SectorLisp/X86/OriginalInterpreterEvalCorrect.lean#L122). Given a finite source evaluation with adequate resources, the original Eval entry and input RAM representation, valid Lisp data, and the initialized keyboard/IRET-only PRINT profile, derive a finite machine execution with the specified returned value, final state and ordered BIOS events.
- [x] **GC correctness** — [`original_interpreter_gc_correct`](../SectorLisp/X86/OriginalInterpreterGcCorrect.lean#L151). Given valid collection data, the original GC entry and calling convention, and sufficient stack/heap capacity, derive a finite collection execution preserving the represented Lisp value, old cells and caller frame, with the exact instruction count.

Each entry documents its assumptions and guarantees alongside the theorem. The current Eval entry uses the constructed firmware profile below. Its ordered I/O contract uses the initialized keyboard queue and IRET-only PRINT profile.

## Current implementation and supporting proofs

- [x] Fix the concrete implementation being proved.
  - [x] Pin the [original assembly source](https://github.com/jart/sectorlisp/blob/162c845c1dc3d0ac445951b6ef5af9f660682143/sectorlisp.S) and build configuration.
  - [x] Assemble/link it to the exact binary represented by [Binary.bytes](../SectorLisp/X86/Binary.lean#L9).
  - [x] Check the fixed 512-byte length — [Binary.size](../SectorLisp/X86/Binary.lean#L66).
- [x] Retain the representation, collection and ordered-I/O proofs used by the current entries.
  - [x] State/heap representation — [RuntimeEvalRep](../SectorLisp/X86/RuntimeEvalRep.lean#L15).
  - [x] GC copy/movement and legal resource-bounded execution — [gc_collection_lisp_refines_budget](../SectorLisp/X86/GcCollectionBudget.lean#L23) and [runtime_collection_rep](../SectorLisp/X86/RuntimeGcRep.lean#L33).
  - [x] Ordered BIOS input/output execution — [BiosExecution](../SectorLisp/X86/BiosExecution.lean#L84). READ includes input consumption and echo; PRINT includes ordered output requests.
- [x] Construct the guarded original firmware profile and its main entries.
  - [x] Compare the actual 25-step keyboard body with any first-outer-IRET path, retaining all AF choices — [first_iret_comparison](../SectorLisp/X86/KeyboardSiteTraceKernelCheck.lean) and [original_any_body_effects](../SectorLisp/X86/KeyboardAnyBodyKernelCheck.lean).
  - [x] Preserve the whole remaining RAM queue and private cursor across every admitted keyboard call — [any_keyboard_call](../SectorLisp/X86/KeyboardAnyCallKernelCheck.lean).
  - [x] Construct CPU/service transport over the same admitted traces, with the existing IRET-only PRINT profile — [original_transport](../SectorLisp/X86/OriginalFirmwareTransportKernelCheck.lean).
  - [x] Construct both guarded keyboard and teletype availability interfaces — [availability](../SectorLisp/X86/OriginalFirmwareTransportKernelCheck.lean).
  - [x] Construct fixed interpreter code and the initialized profile with a nonempty compatible queue — [nonempty_compatible](../SectorLisp/X86/OriginalFirmwareInhabitedKernelCheck.lean). This checks firmware nonvacuity, not arbitrary Eval budget existence.
  - [x] Instantiate the fixed-binary Eval execution and every-actual-first-return theorems — [main entries](../SectorLisp/X86/OriginalMainFirmwareKernelCheck.lean).
  - [x] Construct one common source/machine pair satisfying all four readable main hypotheses, and apply that main to derive actual Eval execution — [joint_hypotheses and actual_eval_execution](../SectorLisp/X86/OriginalInterpreterEntryWitness.lean). The witness evaluates NIL at IP409/BX2 with the original name records and a nonempty keyboard queue; it checks joint inhabitability, not all-program completeness.

The underlying [resource-bounded original-interpreter entry](../SectorLisp/X86/AdmittedCompleteOriginalKernelCheck.lean) retains explicit BIOS compatibility, guarded availability, initial representation and finite resource hypotheses. The current [main entries](../SectorLisp/X86/OriginalMainFirmwareKernelCheck.lean) instantiate transport and availability with the constructed firmware profile. Commands are listed in [audit.md](../audit.md#original-8086-constructed-firmware-and-main-entries).

## Historical withdrawn contracts

The following checklist records the unfinished status of the earlier refinement claims. Its theorem links and withdrawal evidence are retained for historical reference.

- [ ] Complete the legacy concrete-machine refinement claim.
  - [ ] Establish usable reader/evaluator recursive machine duties — [runtime_eval_budget_reader_closed_first_return_refines](../SectorLisp/X86/RuntimeBudgetReaderClosedFirstReturnRefinement.lean#L12).
- [ ] Establish usable legacy central routine-entry refinement results. These statements depend on the impossible global PRINT firmware premise.
  - [ ] Eval — [runtime_eval_budget_semantic_first_return_refines](../SectorLisp/X86/RuntimeBudgetSemanticFirstReturnRefinement.lean#L17).
  - [ ] Evlis — [runtime_evlis_budget_semantic_first_return_refines](../SectorLisp/X86/RuntimeBudgetSemanticFirstReturnRefinement.lean#L34).
  - [ ] Evcon — [runtime_evcon_budget_semantic_first_return_refines](../SectorLisp/X86/RuntimeBudgetSemanticFirstReturnRefinement.lean#L51).
  - [ ] Apply, including primitives — [runtime_apply_budget_semantic_first_return_refines](../SectorLisp/X86/RuntimeBudgetSemanticFirstReturnRefinement.lean#L68).
  - [ ] Relate actual first-return observations to the same semantic result/state/events — [runtime_eval_budget_observed_semantic_refines](../SectorLisp/X86/RuntimeBudgetSemanticFirstReturnRefinement.lean#L87).

At the withdrawn legacy Eval theorem's signature, `ReaderFirmwareEnvironment`, `PrintObservedFirmwareEnvironment` and `RuntimeEvalBudget` are explicit premises. Its conclusion combines first-return execution, observed behavior and the car-first evaluation relation for the same result, state and ordered events, returning a pointer to a represented Lisp value.

The kernel-checked [firmware counterstate](../SectorLisp/X86/FirmwareCounterstateKernelCheck.lean) proves `¬ PrintFirmwareEnvironment` and `¬ PrintObservedFirmwareEnvironment`, explaining the withdrawal of that legacy contract and completion claim. The current readable Eval entry uses the separately constructed firmware profile described above.

The historical counterstate and scoped-entry commands are listed in [audit.md](../audit.md#original-8086-interpreter-proofs).
