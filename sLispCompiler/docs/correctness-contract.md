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

The loader proof is now split at an explicit compiler boundary. Successful
assembly supplies the native-code capacity bound; runtime patching preserves
the pinned 471-byte array size; and the fixed `0x7c0` data segment and `0x2000`
code segment make all in-range writes physically disjoint from the BIOS
vectors and stubs. `LoaderConsistency.lean` composes functional data, runtime
and native-code write lists into `LoadImageWritesConsistent`. Consequently the
remaining loader obligation is not an emulator claim: it is the source-level
proof that `Full.compile` constructs a functional data-write list and exposes
the checked `compileImage` postconditions.

The complete runtime-budget refinement lives in the repository-root
`SectorLisp` source tree. The compiler-local `SectorLisp` tree is a
byte-identical subset, but lacks the refinement dependency closure. The proof
build therefore uses one root-backed `SectorLisp` library; loading both trees
would duplicate module names. `RuntimeBudgetBridge.lean` now fixes the reader
and printer environments and packages the runtime resource certificate. It
kernel-checks that the same run has an actual first return, exact observed
events, and projected Sector Lisp semantics, including GC, READ and PRINT.
This bridge does not by itself prove the full-image transition from native code at
`CS = 0x2000` into its patched runtime entries. That transition remains a
separate, explicit compiler-refinement obligation.
