# Contribution priorities

1. **Make the Lean code easier to read and understand.**
   Improve names, organization, comments and explanations of the semantics, representation invariants and proof boundaries. Preserve existing results and make assumptions and verification evidence easy to trace.

2. **Provide a WebAssembly backend and prove our Sector Lisp → Wasm compiler correct.**
   Survey relevant work by other contributors, reuse suitable implementations and formalizations with clear attribution and version provenance, and integrate a usable backend. Establish the required Wasm machine/runtime semantics and compiler correctness, including GC and observable I/O under explicit resource and host assumptions. Keep finite test evidence separate from formal proofs; the existing tested backend does not yet have an established correctness proof.

*Work aided by Muse Spark, Codex, Claude.*
