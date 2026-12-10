# sLispCompiler

A Lean compiler from Sector Lisp to 16-bit 8086 machine code. The direct Sector
Lisp interpreter is a separate sibling project:
[`../sLispInterpreter`](../sLispInterpreter/README.md). Each package has its own
Lake configuration, tests, pinned model snapshot and evidence. The root
semantics project remains independent. The default target here is
`SlispCompiler`; `Main.lean` is the `slispc` executable.

All Lean compute runs on remote host. Reproduce from this package with fresh job IDs:

```sh
python3 scripts/sync-run.py compiler-baseline-fresh --emulator-only
python3 scripts/sync-run.py compiler-fuzz-fresh --fuzz-only
```

The helper exports the exact package tree as a genuine Git commit, recording
its combined-repository revision and tree hash. It bundles against the retained
original source ancestor and submits the existing task-owned remote host worktree.
It does not modify the shared Python/Lean installation or another writer's
staged files. The prepared remote host must contain the pinned source ancestor.

The compiler and corpus are unchanged by the split. Historical acceptance
passed 128 full fixtures, 256 model checks, 636 generated cases (502 distinct
source/input pairs), and five capacity cases. Independent validation uses
Unicorn 2.1.4, 16-bit mode, against the pinned original Sector Lisp binary.
These finite tests are not a correctness proof.

See [the compiler workflow](docs/emulator-validation.md),
[semantic domain](docs/semantic-domain.md), and [collected evidence](evidence/README.md).
The compiler's 8086 simulator remains [archived](docs/archived-8086-simulator.md).
The experimental compiler-based REPL remains historical work; the tested direct
source REPL is in the sibling interpreter package. No sector-size restriction
is imposed on compiler output.
