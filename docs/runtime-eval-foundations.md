# Runtime ISA and assembly evaluator foundations

Eighteen new source modules are integrated for serial remote host kernel checking. `evidence/runtime-eval-foundation-source-integration.json` records their exact hashes and 120 requested axiom audits. This integration record does not certify compilation or complete evaluator correctness.

`StringData`, `FullCore`, `LogicData`/`LogicCore`, `ByteData`/`RuntimeCore` and `FixedRuntimeSites` extend instruction coverage on the existing machine State. Conservative wrapper proofs are intended to transport existing Core GC executions while keeping their exact endpoints. TEST/XOR auxiliary flags are independent choices for each step; no fixed AF convention is introduced. The fixed-site inventory is a consumed-byte decoding certificate, not a proof of all reachable control flow.

`InterruptData`, `InterruptFrame`, `BiosReturn`, `ArchitectureCore` and `BiosEnvironment` model actual INT/IRET stack/vector operations and explicitly stated keyboard/video interfaces. BIOS handler effects remain separate from the Lisp primitives. ABI register/memory preservation and BIOS behavior are premises to be justified for the selected environment, rather than global preservation defaults.

`AsmBinding` and `AssemblyEval` describe assembly-specific lookup, binding order and evaluation rules. Pending READ/PRINT effects are explicit. `PrintHeader`, `AssemblyRep` and `AssemblyFrame` connect actual memory/encoded pointer identity to that model and transport the verified GC/Cons execution contracts. `InitialSymbols` describes the entire initial NUL string chain, including image bytes scanned as names; the first writable empty slot is handled separately from the immutable executable prefix.

All new Lean execution is restricted to remote host. The verified Core and complete conditional GC proof sources remain unchanged. Each accepted new job must retain a clean input receipt, exact transitive import provenance, standard-axiom audit and immutable source/artifact checkpoint. The complete evaluator and fixed-binary theorem remain active work.
