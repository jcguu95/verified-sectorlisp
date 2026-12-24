## Semantics

1. **Sector Lisp evaluation, GC and I/O.**
   We formalize the original 8086 implementation’s Lisp behavior: Eval/Evlis/Evcon/Apply, primitives, car-first garbage collection, and ordered READ/PRINT effects. The specification records results, state changes and BIOS events. See [concrete evaluation](SectorLisp/AssemblyConcreteEval.lean), [car-first evaluation](SectorLisp/AssemblyCarFirstEval.lean), [READ](SectorLisp/AssemblyRead.lean) and [PRINT](SectorLisp/AssemblyPrint.lean).

2. **8086 machine execution.**
   The [8086 model](SectorLisp/Intel8086) describes registers, memory, instruction execution and control flow, including modeled interrupt behavior. The original interpreter and the compiler’s patched runtime are concrete machine code executed within this model. Their correctness connects machine execution to the Sector Lisp specification, under explicit representation, resource and BIOS/RAM assumptions.

3. **WebAssembly machine and runtime semantics.**
   Formal Wasm execution semantics and a simulation connecting the Wasm runtime to the Sector Lisp specification are *not established*. The existing [Wasm contract](sLispCompiler/SlispCompiler/Wasm/Contract.lean) and [backend documentation](sLispCompiler/docs/wasm-backend.md) describe the intended observations and instruction subset; they are not a completed formal machine semantics or runtime correctness proof.

## Proofs

1. **Correctness proofs for the original Sector Lisp 8086 interpreter.**
   The interpreter comes from [jart/sectorlisp](https://github.com/jart/sectorlisp), specifically the pinned [sectorlisp.S](https://github.com/jart/sectorlisp/blob/162c845c1dc3d0ac445951b6ef5af9f660682143/sectorlisp.S). We recorded its 512-byte assembled binary and build provenance in the [machine manifest](machine/build-manifest.json), represented the exact bytes in [Lean](SectorLisp/X86/Binary.lean), and developed proofs connecting decoded instruction execution to the formal Lisp specification. This covers Eval/Apply, recursive evaluation, primitives, GC, READ and PRINT under the stated assumptions. GC proofs relate concrete movement and copying to the specified collector and represented results; I/O proofs relate input consumption, output and ordered BIOS events to the specified state changes. The upstream assembly is the implementation being verified; our contribution is its formal models and correctness proofs. Results have explicit representation, resource and firmware assumptions and do not establish correctness of the entire boot process, arbitrary inputs or physical hardware. See [SectorLisp](SectorLisp).

2. **Our Sector Lisp → 8086 compiler, written in Lean.**
   The [compiler](sLispCompiler) generates native code together with a patched version of the original runtime. A separate end-to-end theorem, with retained successful Lean verification evidence, establishes that successful compilation, finite source evaluation and the stated resource and environment conditions yield a legal execution preserving the result and observable I/O and reaching the agreed exit. This includes the compiled image’s runtime, GC, READ/PRINT and loader interfaces; it is a separate result from the original interpreter proofs.

3. **Our direct Sector Lisp interpreter, written in Lean.**
   The independent [sLispInterpreter](sLispInterpreter) evaluates source directly, with a REPL, dynamic bindings, GC, READ and PRINT; it uses neither the compiler nor a CPU simulator. It has passed finite comparisons against the original 8086 implementation; formal correctness is *not established*. The compiler also contains the smaller [SourceEval](sLispCompiler/SlispCompiler/SourceEval.lean) reference interpreter for a limited subset; a correctness theorem connecting that executable evaluator to the formal evaluation relation is *not established*.

4. **Our Sector Lisp → WebAssembly compiler backend, written in Lean.**
   The [Wasm backend](sLispCompiler/docs/wasm-backend.md) emits WebAssembly text, which is encoded to binary and executed in Wasmtime, with its own runtime for evaluation, GC, READ and PRINT. Retained validation records show 780 program comparisons against our Lean interpreter and the original 8086 interpreter, covering 40 declared semantic rule families and 32 additional unit/CLI checks. These are finite tests; formal Wasm compiler and runtime correctness are *not established*. The 8086 correctness theorem does not establish Wasm correctness. Browser UI integration remains future work.

*Work aided by Muse Spark, Codex, Claude.*
