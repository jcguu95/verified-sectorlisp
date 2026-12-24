# WebAssembly machine and runtime semantics

[All progress trees](README.md) · [Project README](../README.md)

Partial proof foundation. Full module initialization and complete interpreter simulation are *not established*. The proof target is actual Wasm instructions, memory and calls, not an abstract reimplementation of the runtime.

- [ ] Complete the exact-module machine/runtime connection.
  - [x] Select and pin [Iris-Wasm Lean](https://github.com/elefthei/iris-wasm-lean/tree/cbda7a8c9fb39f89b1e3ddcff22400fde26fd1ad) as the underlying Wasm semantics.
  - [x] Represent the shipped 4,612-byte module — [Binary.bytes](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L242) and [byte_count](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L245).
  - [x] Decode selected exact function windows with the kernel.
    - [x] Allocation, copy and collection — [alloc_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L265), [copy_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L319), [collect_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L331).
    - [x] Scanner, intern and READ29/30/31 — [scan_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L420), [intern_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L398), [readObject_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L387), [readList_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L376), [readValue_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L365).
    - [x] Object/list PRINT — [printObject_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L465) and [printList_decoded](../wasm-interpreter-proof/SectorLispWasm/Binary.lean#L476).
  - [x] Construct execution using the underlying reduction semantics.
    - [x] Instruction contexts and actual stores — [reduce_append](../wasm-interpreter-proof/SectorLispWasm/Execution.lean#L7) and [cell_store_execution](../wasm-interpreter-proof/SectorLispWasm/Execution.lean#L75).
    - [x] Finite linear-memory updates — [memoryView](../wasm-interpreter-proof/SectorLispWasm/Memory.lean#L7) and [update_lookup_other](../wasm-interpreter-proof/SectorLispWasm/Memory.lean#L26).
    - [x] Native calls, frames and original caller returns — [call_native_execution](../wasm-interpreter-proof/SectorLispWasm/Calls.lean#L38).
  - [x] Define explicit host observations and continuations.
    - [x] Input, output and events — [HostWorld](../wasm-interpreter-proof/SectorLispWasm/HostModel.lean#L20) and [browserReply](../wasm-interpreter-proof/SectorLispWasm/HostModel.lean#L61).
    - [x] Lift native execution into the host model — [browser_call_native_execution](../wasm-interpreter-proof/SectorLispWasm/HostNative.lean#L8).
  - [ ] Prove complete module decoding, validation and instantiation against this semantics. The executable [Decoder.decode](../wasm-interpreter-proof/SectorLispWasm/Decoder.lean#L126) is present; that alone is not a validation/instantiation theorem.
  - [ ] Derive the initial memory, globals, tables, function bindings and name representation from the instantiated module.
  - [ ] Resolve the original reader’s 31 initial name records versus the runtime’s 12-entry builtin table.
  - [ ] Compose every interpreter procedure — see [Wasm interpreter](interpreter-wasm.md).

The current theorems use concrete closure/global bindings, finite nonwrapping memory and resources, and normal modeled host replies. Chrome/Firefox engines and the JavaScript callback implementation are not themselves proved.
