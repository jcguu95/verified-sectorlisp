# Sector Lisp → 8086 correctness contract

`SlispCompiler/Correctness/Contract.lean` is the shared boundary for the
compiler proof. It deliberately separates the following obligations:

1. assembler labels and complete decoder coverage;
2. exact loader bytes, registers and segments;
3. architectural execution with ordered BIOS events;
4. compiler preservation of the concrete Sector Lisp semantics, including
   GC, READ and PRINT; and
5. a resource-bounded execution that reaches the image's declared exit.

The contract uses `AssemblyConcrete.Eval`, `BiosExecution`, `RuntimeEvalRep`
and the actual `Full.compile`/`Image` definitions. A finite test run, emulator
agreement or a successful historical build does not inhabit `ProofBundle`.
The semantic derivation in `RunResources` states source termination and exact
events; it does not assume a machine endpoint. `EndToEndCorrect` must construct
that endpoint and prove its instruction bound.

The existing `bios_execution_steps` and `bios_execution_observed` theorems
discharge `EventExecutionCorrect`. The executable decoder checks now discharge
`AssemblerDecoderCorrect` and `FullDecoderCorrect`, and successful assembly
discharges `AssemblerLabelsCorrect`. Loader registers are proved directly;
loader bytes are proved from `LoaderImageInvariant`, whose remaining compiler
output proof is explicit rather than assumed. Compiler refinement and the
resource-bounded end-to-end composition remain open proof obligations.
