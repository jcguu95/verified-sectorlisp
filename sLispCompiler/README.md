# sLispCompiler

The Lean **Sector Lisp → WebAssembly** backend passed 780 program comparisons
against the Lean interpreter and original Sector Lisp, all 40 declared semantic
branches, and 32 additional unit/CLI checks. Validation uses Wasmtime 39.0.0
and Unicorn 2.1.4 on remote host. These are finite tests, without a correctness proof.
See the [Wasm workflow, runtime contract and evidence](docs/wasm-backend.md).

Reproduce the Wasm validation from a prepared remote host environment with a fresh ID:

```sh
python3 scripts/wasm-sync-run.py wasm-acceptance-fresh
```

The existing backend compiles Sector Lisp to 16-bit 8086 machine code. The direct Sector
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

The compiler and corpus are unchanged by the split. New split-package jobs
`split-compiler-baseline-r1` and `split-compiler-fuzz-r1` passed 128 full fixtures,
256 model checks, 636 generated cases (502 distinct source/input pairs), and
five capacity cases. Independent validation uses
Unicorn 2.1.4, 16-bit mode, against the pinned original Sector Lisp binary.
These finite tests are not a correctness proof.

Verify the retained evidence locally (Python 3.9 or later, no Lean execution):

```sh
python3 scripts/verify-compiler-artifacts.py evidence/split-validation-artifacts.tar.gz \
  --sha256 da3d24199236398232643eea4bf2c49859199e855a671da55084807aaaa4622b \
  --baseline-receipt evidence/split-compiler-baseline-r1-receipt.json \
  --fuzz-receipt evidence/split-compiler-fuzz-r1-receipt.json \
  --output evidence/split-verification.json
```

The check binds exact package exports to canonical Git revisions and verifies
source, dependency, report and 764 generated machine-code hashes. Raw AX,
heap/atom data, reader cache, ordered BIOS events and remaining input are
compared in the emulator runs; their loader and firmware profile are explicit
in the workflow below.

See [the compiler workflow](docs/emulator-validation.md),
[semantic domain](docs/semantic-domain.md), and [collected evidence](../docs/verification-archive.md#historical-records).
The compiler's 8086 simulator remains [archived](docs/archived-8086-simulator.md).
The experimental compiler-based REPL remains historical work; the tested direct
source REPL is in the sibling interpreter package. No sector-size restriction
is imposed on compiler output.
