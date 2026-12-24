# Our Sector Lisp interpreter, written in WebAssembly

[All progress trees](README.md) · [Project README](../README.md)

The direct browser interpreter is implemented and tested. Its complete formal correctness proof is *not established*. Completed subproofs remain useful code-navigation landmarks.

- [x] Implement direct source evaluation in Wasm.
  - [x] Reuse the native runtime — [eval](../sLispCompiler/SlispCompiler/Wasm/runtime-core.wat#L191), [apply](../sLispCompiler/SlispCompiler/Wasm/runtime-core.wat#L135), [collect](../sLispCompiler/SlispCompiler/Wasm/runtime-core.wat#L96).
  - [x] Read source directly and print values — [read_value](../sLispCompiler/SlispCompiler/Wasm/runtime-io.wat#L93) and [print_object](../sLispCompiler/SlispCompiler/Wasm/runtime-io.wat#L111).
  - [x] Keep browser JavaScript as source preparation, host callbacks and presentation — [sourceText](../sLispCompiler/browser-interpreter/interpreter.js#L10), [Wasm instance](../sLispCompiler/browser-interpreter/interpreter.js#L52), [Worker entry](../sLispCompiler/browser-interpreter/worker.js#L3).
- [x] Deliver a usable standalone demo.
  - [x] Embed runtime/Worker/examples in one HTML file — [packager](../sLispCompiler/browser-interpreter/package.py#L5).
  - [x] Include 14 indented examples, including metacircular evaluation, Church arithmetic, differentiation and list/tree operations — [example list](../sLispCompiler/browser-interpreter/package.py#L8).
  - [x] Enable Matrix rain and PROGRAM shorthand by default; remove the requested explanatory blocks/settings — [Matrix drawing](../sLispCompiler/browser-interpreter/matrix-rain.js#L18) and [default source preparation](../sLispCompiler/browser-interpreter/worker.js#L7).
  - [x] Publish [GitHub Pages demo](https://jcguu95.github.io/verified-sectorlisp/) and link it from the README.
- [x] Run finite tests and Chrome interaction checks.
  - [x] 780 sealed runtime cases and 733 direct-text cases across 40 declared families — [validation details](../sLispCompiler/browser-interpreter/README.md#L40).
  - [x] Additional resource/host, packaged Worker, UI and example tests.
  - [x] Four advanced examples and Canvas drawing in headless Chrome.
- [ ] Complete updated browser acceptance.
  - [ ] Verify the updated LAN deployment and Firefox/file-loading behavior. Earlier user success with the demo does not certify every later revision.
- [ ] Prove the complete actual Wasm interpreter correct.
  - [x] Establish the [selected-instruction/linear-memory/call/host foundation](wasm-semantics.md).
  - [x] Prove allocation and car-first GC under explicit representations/resources.
    - [x] Allocation call execution — [alloc_call_execution](../wasm-interpreter-proof/SectorLispWasm/AllocFull.lean#L168).
    - [x] Complete recursive copy — [copy_correct](../wasm-interpreter-proof/SectorLispWasm/CopyCorrect.lean#L9).
    - [x] Actual movement/compaction — [move_compact_correct](../wasm-interpreter-proof/SectorLispWasm/MoveCompact.lean#L33).
    - [x] Complete native collect and source/value preservation — [collect_correct](../wasm-interpreter-proof/SectorLispWasm/CollectCorrect.lean#L87) and [collect_refines_value](../wasm-interpreter-proof/SectorLispWasm/CollectRefinement.lean#L50).
  - [x] Prove complete mutually recursive object/list PRINT.
    - [x] Object PRINT — [print_object_simulation](../wasm-interpreter-proof/SectorLispWasm/PrintCorrect.lean#L11).
    - [x] List PRINT — [print_list_simulation](../wasm-interpreter-proof/SectorLispWasm/PrintCorrect.lean#L45).
    - [x] Make represented memory and uniform finite resource bounds explicit — [PrintSimulation](../wasm-interpreter-proof/SectorLispWasm/PrintSimulation.lean#L14).
  - [x] Prove complete native READ against the existing finite source reader, under explicit raw-cache/pending entry compatibility and representation/resource premises.
    - [x] Key input/cache/echo/events — [read_key_refines](../wasm-interpreter-proof/SectorLispWasm/ReadKeyRefinement.lean#L62).
    - [x] Complete recursive scanner — [scan_refines](../wasm-interpreter-proof/SectorLispWasm/ScanRefinement.lean#L9).
    - [x] Complete name interning and record representation — [intern_correct](../wasm-interpreter-proof/SectorLispWasm/InternCorrect.lean#L29) and [intern_result_representation](../wasm-interpreter-proof/SectorLispWasm/InternCorrect.lean#L91).
    - [x] Source reader memory/state and full scanner connection — [ReaderMemory](../wasm-interpreter-proof/SectorLispWasm/ReadObjectRefinement.lean#L8) and [read_scan_refines](../wasm-interpreter-proof/SectorLispWasm/ReadScanner.lean#L10).
    - [x] Complete atomic object29 READ — [read_object_atom_refines](../wasm-interpreter-proof/SectorLispWasm/ReadObjectRefinement.lean#L16).
    - [x] Complete close-token/NIL list30 branch — [read_list_nil_correct](../wasm-interpreter-proof/SectorLispWasm/ReadListNil.lean#L48).
    - [x] Correct the concrete alloc12 closure to its two additional locals — [allocClosure](../wasm-interpreter-proof/SectorLispWasm/ReadRuntime.lean#L36).
    - [x] Prove native allocation and exact source cons/name/heap/page-state preservation — [reader_alloc_correct](../wasm-interpreter-proof/SectorLispWasm/ReadAllocationMemory.lean#L62).
    - [x] Prove actual list30 entry, complete scanner and token-length save — [read_list_scan_prefix](../wasm-interpreter-proof/SectorLispWasm/ReadListPrefix.lean#L12).
    - [x] Prove the full non-close prefix reaches the exact cons continuation — [read_list_cons_prefix](../wasm-interpreter-proof/SectorLispWasm/ReadListConsPrefix.lean#L8). No child execution is assumed by this prefix theorem.
    - [x] Construct saved head/tail locals, ordered cons arguments and native allocation/caller return — [read_cons_composition](../wasm-interpreter-proof/SectorLispWasm/ReadConsComposition.lean#L9). This composition retains explicit head/tail child-run duties.
    - [x] Construct the original opening-token object29 branch and early caller return — [read_object_list_composition](../wasm-interpreter-proof/SectorLispWasm/ReadObjectList.lean#L9). This composition retains an explicit list30 child-run duty.
    - [x] Derive finite source-only tick costs for every original READ/object/list derivation — [read_cost_exists](../wasm-interpreter-proof/SectorLispWasm/ReadCost.lean#L40).
    - [x] Prove source-cost erasure and exact input-prefix, ordered I/O and monotone heap/frontier observations — [read_source_observations](../wasm-interpreter-proof/SectorLispWasm/ReadCostProperties.lean#L136).
    - [x] Define one source-capacity and actual-state simulation contract — [ReaderInputs](../wasm-interpreter-proof/SectorLispWasm/ReadSimulation.lean#L15).
    - [x] Prove concrete host replies and actual runs retain the input buffer and mutation configuration — [browser_run_reader_frame](../wasm-interpreter-proof/SectorLispWasm/ReadHostFrame.lean#L35).
    - [x] Discharge the complete atomic branch against the shared postcondition — [read_atom_simulation](../wasm-interpreter-proof/SectorLispWasm/ReadAtomSimulation.lean#L9).
    - [x] Discharge the complete NIL branch against the shared postcondition — [read_nil_simulation](../wasm-interpreter-proof/SectorLispWasm/ReadNilSimulation.lean#L10).
    - [x] Compose opening-object entry/tick/list call/return from the uniform list induction hypothesis — [read_opening_simulation](../wasm-interpreter-proof/SectorLispWasm/ReadOpeningSimulation.lean#L9). The list induction hypothesis is discharged by ReadMutualCorrect.
    - [x] Derive all recursive child resources from source-prefix effects, common memory representation and finite budgets — [ReaderInputs.afterPrefix](../wasm-interpreter-proof/SectorLispWasm/ReadChildResources.lean#L32).
    - [x] Compose the complete actual cons branch with exact state/result/I/O, saved locals and allocation — [read_cons_simulation](../wasm-interpreter-proof/SectorLispWasm/ReadConsSimulation.lean#L8).
    - [x] Discharge every native object29 child duty by mutual source induction — [read_object_simulation](../wasm-interpreter-proof/SectorLispWasm/ReadMutualCorrect.lean#L53).
    - [x] Discharge every native list30 child duty by the same mutual source induction — [read_list_simulation](../wasm-interpreter-proof/SectorLispWasm/ReadMutualCorrect.lean#L63).
    - [x] Prove the actual mask equals the raw cache low byte — [reader_cache_low_byte](../wasm-interpreter-proof/SectorLispWasm/ReadValueEntry.lean#L15).
    - [x] Execute native read_value31 entry and reset under pending=low-byte(cache) — [read_value_entry](../wasm-interpreter-proof/SectorLispWasm/ReadValueEntry.lean#L31).
    - [x] Compose the complete original finite Read derivation through call31, scanner, mutual object reader and caller return — [read_value_simulation](../wasm-interpreter-proof/SectorLispWasm/ReadValueCorrect.lean#L69).
  - [ ] Prove Eval/Evlis/Evcon/Apply and table dispatch, integrating GC, READ and PRINT.
    - [x] Connect exact eval22 and evlis17 bodies to the pinned binary and kernel-decode them — [Binary.eval_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L554).
    - [x] Prove actual NIL test, branch bookkeeping and early native return — [eval_nil_after_tick](../wasm-interpreter-proof/SectorLispWasm/EvalNilControl.lean#L28).
    - [x] Prove original Eval NIL rule through complete native eval22 with exact one-tick state — [eval_nil_correct](../wasm-interpreter-proof/SectorLispWasm/EvalRuntime.lean#L48).
    - [x] Prove original Evlis NIL rule through complete native evlis17 with exact one-tick state — [evlis_nil_correct](../wasm-interpreter-proof/SectorLispWasm/EvalRuntime.lean#L67).
    - [x] Kernel-decode the full native assoc13 and pairlis14 bodies and exact binary slices — [Binary.assoc_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L565) and [Binary.pairlis_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L576).
    - [x] Derive source-only finite lookup/binding costs for every original derivation, with erasure back to the original specification — [assoc_cost_exists](../wasm-interpreter-proof/SectorLispWasm/BindingCost.lean#L27) and [pairlis_cost_exists](../wasm-interpreter-proof/SectorLispWasm/BindingCost.lean#L47). These are source certificates, not assumed machine executions.
    - [x] Derive the exact Pairlis allocation count from its source cost — [pairlis_cost_allocation_count](../wasm-interpreter-proof/SectorLispWasm/BindingCost.lean#L64).
    - [x] Prove the original Pairlis NIL rule through complete native call14/tick/hit20/environment-load/caller return — [pairlis_nil_correct](../wasm-interpreter-proof/SectorLispWasm/PairlisNil.lean#L74). No allocation, source I/O or future callee execution is assumed.
    - [ ] Prove complete native assoc13 hit/miss recursion from source lookup induction, including concrete field guards and common state/resources.
    - [ ] Prove complete native pairlis14 binding recursion, including both actual allocations and the original binding precedence.
    - [ ] Supply the raw-cache/pending READ entry compatibility from Eval/Apply and the initialized module. The reader theorem explicitly assumes it; arbitrary source pending is not preserved.
    - [ ] Discharge every recursive child-execution duty from source induction.
    - [ ] Preserve the common heap/name/cache/fuel state and ordered observations across all calls.
  - [ ] Prove complete module validation/instantiation and initial representation — [machine/runtime tree](wasm-semantics.md).
  - [ ] Compose the final finite-source interpreter correctness theorem.

Latest root verification: 2,279 build jobs and 778 owned theorem axiom audits; [receipt](../wasm-interpreter-proof/evidence/binding-support-proof.json). The completed subproofs use finite source derivations, concrete runtime bindings, represented memory, nonwrapping addresses, resource bounds and normal modeled host replies. They are not a proof of the JavaScript engine or physical browser. The 8086 theorem supplies no Wasm execution proof.
