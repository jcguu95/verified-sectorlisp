# Sector Lisp → WebAssembly compiler backend

[All progress trees](README.md) · [Project README](../README.md)

Implemented and tested in Lean. Formal compiler/runtime correctness is *not established*; the 8086 theorem does not prove this backend correct.

- [x] Implement source-to-Wasm generation.
  - [x] Prepare the materialized source image — [prepare](../sLispCompiler/SlispCompiler/Wasm/Frontend.lean#L15).
  - [x] Generate specialized expression entries — [compileNode](../sLispCompiler/SlispCompiler/Wasm/Compiler.lean#L19).
  - [x] Generate the module, globals, data and runtime text — [compile](../sLispCompiler/SlispCompiler/Wasm/Compiler.lean#L43).
  - [x] Define pointer encoding and cell layout — [Encodable](../sLispCompiler/SlispCompiler/Wasm/Representation.lean#L9), [cellAddress](../sLispCompiler/SlispCompiler/Wasm/Representation.lean#L14), [decode_pointerWord](../sLispCompiler/SlispCompiler/Wasm/Representation.lean#L46).
- [x] Supply a native Wasm runtime.
  - [x] Allocation and collection — [alloc](../sLispCompiler/SlispCompiler/Wasm/runtime-core.wat#L39), [copy](../sLispCompiler/SlispCompiler/Wasm/runtime-core.wat#L77), [collect](../sLispCompiler/SlispCompiler/Wasm/runtime-core.wat#L96).
  - [x] Evaluation and primitive dispatch — [apply](../sLispCompiler/SlispCompiler/Wasm/runtime-core.wat#L135) and [eval](../sLispCompiler/SlispCompiler/Wasm/runtime-core.wat#L191).
  - [x] Reader and printer — [read_value](../sLispCompiler/SlispCompiler/Wasm/runtime-io.wat#L93) and [print_object](../sLispCompiler/SlispCompiler/Wasm/runtime-io.wat#L111).
- [x] Run finite acceptance tests.
  - [x] Retained 780 comparisons, 40 declared semantic rule families and 32 additional unit/CLI checks — [backend documentation](../sLispCompiler/docs/wasm-backend.md).
  - [x] Reuse the runtime for the [direct browser interpreter](interpreter-wasm.md).
- [ ] Prove the compiler correct against source evaluation.
  - [x] State intended observable correspondence — [Observation](../sLispCompiler/SlispCompiler/Wasm/Contract.lean#L7) and [Corresponds](../sLispCompiler/SlispCompiler/Wasm/Contract.lean#L20).
  - [ ] Prove source lowering and specialized expression generation preserve the formal evaluation relation.
  - [ ] Prove the generated complete module and runtime execute correctly in the [Wasm machine semantics](wasm-semantics.md).
  - [ ] Compose these into a compiler correctness theorem.

The current paused proof effort targets the direct Wasm interpreter. Runtime lemmas may later help this backend, but they do not yet establish compiler correctness.
