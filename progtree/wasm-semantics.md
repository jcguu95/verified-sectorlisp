# WebAssembly machine and runtime semantics

[All progress trees](README.md) · [Project README](../README.md)

Partial proof foundation. Full module initialization and complete interpreter simulation are *not established*. The proof target is actual Wasm instructions, memory and calls, not an abstract reimplementation of the runtime.

- [ ] Complete the exact-module machine/runtime connection.
  - [x] Select and pin [Iris-Wasm Lean](https://github.com/elefthei/iris-wasm-lean/tree/cbda7a8c9fb39f89b1e3ddcff22400fde26fd1ad) as the underlying Wasm semantics.
  - [x] Represent the shipped 4,604-byte repaired module — [EvconRepairBinary.bytes](../wasm-interpreter-proof/SectorLispWasm/EvconRepairBinary.lean#L223) and [byte_count](../wasm-interpreter-proof/SectorLispWasm/EvconRepairBinary.lean#L225). The legacy4,612bytes and decoding proofs remain preserved in `Binary.lean`.
  - [x] Kernel-connect33 current body/declaration windows, including repaired Evcon18 — [evcon_decoded](../wasm-interpreter-proof/SectorLispWasm/EvconRepairBinary.lean#L395). The older individual window proofs below refer to retained legacy offsets; current window equalities transport the unchanged body arrays.
  - [x] Decode selected exact function windows with the kernel.
    - [x] Allocation, copy and collection — [alloc_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L268), [copy_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L322), [collect_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L334).
    - [x] Scanner, intern and READ29/30/31 — [scan_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L423), [intern_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L401), [readObject_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L390), [readList_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L379), [readValue_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L368).
    - [x] Object/list PRINT — [printObject_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L468) and [printList_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L479).
  - [x] Construct execution using the underlying reduction semantics.
    - [x] Instruction contexts and actual stores — [reduce_append](../wasm-interpreter-proof/SectorLispWasm/Execution.lean#L7) and [cell_store_execution](../wasm-interpreter-proof/SectorLispWasm/Execution.lean#L75).
    - [x] Finite linear-memory updates — [memoryView](../wasm-interpreter-proof/SectorLispWasm/Memory.lean#L7) and [update_lookup_other](../wasm-interpreter-proof/SectorLispWasm/Memory.lean#L26).
    - [x] Native calls, frames and original caller returns — [call_native_execution](../wasm-interpreter-proof/SectorLispWasm/Calls.lean#L38).
  - [x] Define explicit host observations and continuations.
    - [x] Input, output and events — [HostWorld](../wasm-interpreter-proof/SectorLispWasm/HostModel.lean#L20) and [browserReply](../wasm-interpreter-proof/SectorLispWasm/HostModel.lean#L61).
    - [x] Lift native execution into the host model — [browser_call_native_execution](../wasm-interpreter-proof/SectorLispWasm/HostNative.lean#L8).
  - [x] Kernel-decode all remaining evaluator body windows — [Evcon18](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L588), [Apply19](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L598), [Application20](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L608) and [Dynamic21](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L618).
  - [x] Connect exact global/table sections to their typed declarations.
    - [x] Decode actual globals212..280, including immutable initial-count0 and dynamic counter11 — [globals_binary_decoded](../wasm-interpreter-proof/SectorLispWasm/InterpreterLayout.lean#L47).
    - [x] Decode actual table section199..203: one empty table — [tables_binary_decoded](../wasm-interpreter-proof/SectorLispWasm/InterpreterLayout.lean#L52).
    - [x] Identify the immutable-zero initial-count declaration — [initial_count_zero](../wasm-interpreter-proof/SectorLispWasm/InterpreterLayout.lean#L43).
    - [ ] Derive these values and concrete bindings in the actual instantiated store. Declaration decoding is not instantiation correctness.
  - [x] Connect full cell Eval address/index/static-skip instructions to represented source cells — [eval_cell_after_tick](../wasm-interpreter-proof/SectorLispWasm/EvalCellControl.lean#L55). QUOTE now reaches the original caller; full recursive interpreter and initialization remain open.
  - [x] Construct the actual native31/cache-mask/pending8 state transition for arbitrary old pending — [read_value_reset_entry](../wasm-interpreter-proof/SectorLispWasm/ReadValueReset.lean#L42). Complete reader state/memory and actual Apply19 READ23 are now proved under explicit metadata; shared source metadata and initialization remain open.
  - [x] Derive the complete reader global frame from actual native stores and recursive execution — [ReaderStoreFrame.trans](../wasm-interpreter-proof/SectorLispWasm/ReadFrame.lean#L13). Initial0/dynamic11 are retained through full native31; full EvalMemory and actual Apply19 READ23 are now proved under explicit initial premises; shared source metadata and initialization remain open.
  - [x] Construct complete native31 with allocated-cell representation and physical capacity — [evaluator_read_heap_correct](../wasm-interpreter-proof/SectorLispWasm/ReadHeapMemory.lean#L36). The source atomic map is unchanged; the actual lower-byte frame is now proved through all reader branches.
  - [x] Construct complete native31 with full evaluator memory, including physical atomic halfword loads — [evaluator_read_memory_correct](../wasm-interpreter-proof/SectorLispWasm/ReadEvalMemory.lean#L44). This uses an explicit INITIAL protected atomic-domain bound; deriving that bound from concrete initialization remains open.
  - [x] Construct actual native Apply19 READ23 through dispatch, hit16, complete native31 and both return labels — [apply_read_correct](../wasm-interpreter-proof/SectorLispWasm/ApplyReadCorrect.lean#L33). Source-only finite READ determines the budget; initialized/shared metadata integration remains open.
  - [x] Derive finite costs for ALL18 original evaluator constructors with concrete finite READ/PRINT source contracts — [original_eval_cost_exists](../wasm-interpreter-proof/SectorLispWasm/PrimitiveCostConcrete.lean#L58). Source-only costs retain original collector order/state/events; complete machine mutual simulation and metadata initialization remain open.
  - [x] Execute the actual native19 resolve prefix, including all Assoc13 lookup children, and reach the real recursive Apply19 instruction — [apply_resolve_lookup](../wasm-interpreter-proof/SectorLispWasm/ApplyResolveLookup.lean#L12). Lookup result encoding and the full evaluator/memory/I-O frame are derived. The remaining recursive Apply duty and complete interpreter simulation remain open.
  - [x] Execute actual anonymous Apply19 through complete Pairlis14 and CURRENT post-Pairlis body refetch to the real Eval22 instruction — [apply_anonymous_binding](../wasm-interpreter-proof/SectorLispWasm/ApplyAnonymousBinding.lean#L50). Full evaluator state/memory and result encoding are derived; the remaining Eval child and shared interpreter proof remain open.
  - [x] Discharge actual Eval NIL/symbol/QUOTE and Evlis NIL against one full caller/state/memory/ordered-I-O contract — [evaluation_symbol_simulation](../wasm-interpreter-proof/SectorLispWasm/EvaluationBase.lean#L44). Resolve and anonymous branches now consume the same uniform child contract; complete mutual child discharge/source-capacity certificates/metadata initialization remain open.
  - [ ] Prove complete module decoding, validation and instantiation against this semantics. The executable [Decoder.decode](../wasm-interpreter-proof/SectorLispWasm/Decoder.lean#L126) is present; that alone is not a validation/instantiation theorem.
  - [ ] Derive the initial memory, globals, tables, function bindings and name representation from the instantiated module.
  - [ ] Resolve the original reader’s 31 initial name records versus the runtime’s 12-entry builtin table.
  - [ ] Compose every interpreter procedure — see [Wasm interpreter](interpreter-wasm.md).

The current theorems use concrete closure/global bindings, finite nonwrapping memory and resources, and normal modeled host replies. Chrome/Firefox engines and the JavaScript callback implementation are not themselves proved.

- [x] Derive actual later-child resources after arbitrary source I/O and compose Evlis cons under the common full evaluator contract — [EvaluationInputs.afterPrefix](../wasm-interpreter-proof/SectorLispWasm/EvaluationPrefix.lean#L26) and [evaluation_evlis_cons](../wasm-interpreter-proof/SectorLispWasm/EvaluationEvlis.lean#L10). Two uniform child hypotheses and the source allocation ceiling remain explicit; complete mutual correctness is *not established*.
