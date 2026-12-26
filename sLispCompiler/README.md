# sLispCompiler

Recorded validation of the Lean **Sector Lisp → WebAssembly** backend passed 780 program comparisons
against the Lean interpreter and original Sector Lisp, all 40 declared semantic
branches, and 32 additional unit/CLI checks. Validation uses Wasmtime 39.0.0
and Unicorn 2.1.4. These are finite tests; the Wasm backend has no correctness proof.
See the [Wasm workflow, runtime contract and evidence](docs/wasm-backend.md).

Run validation on Linux x86-64 with Python 3.9 at `/usr/bin/python3.9` and an
existing `leanprover/lean4:v4.35.0-rc3` runtime. Set
`SECTORLISP_LEAN_RUNTIME` to that runtime's absolute directory. Use the existing
Unicorn 2.1.4 and Wasmtime 39.0.0 wheels at the paths below. Restore the source
interpreter archive from the [public verification archive](../docs/verification-archive.md#rebuild-inputs)
first, then run from this package:

```sh
: "${SECTORLISP_LEAN_RUNTIME:?Set the absolute directory of an existing Lean 4.35.0-rc3 runtime}"
test -f ../sLispInterpreter/evidence/split-validation-artifacts.tar.gz
test -f build/unicorn-linux.whl
test -f build/wasmtime-Linux-x86_64/engine.whl
mkdir -p build
cp ../sLispInterpreter/evidence/split-validation-artifacts.tar.gz build/wasm-reference.tar.gz
/usr/bin/python3.9 scripts/wasm-build.py
/usr/bin/python3.9 scripts/wasm-check.py
/usr/bin/python3.9 scripts/wasm-unit-check.py
```

The [Wasm reproduction instructions](docs/wasm-backend.md#reproduce-the-compiler-validation)
record the pinned reference archive and the execution flow.

The 8086 backend compiles Sector Lisp to 16-bit machine code. Its formal entry is
[`compiler_correct`](SlispCompiler/Correctness/CompilerCorrect.lean#L175): under
successful compilation and the explicit environment and finite source-resource
contracts, it produces an execution with the specified value, state and I/O.
See the [compiler proof tree](../progtree/compiler-8086.md) for the definitions
and dependencies. The direct Sector Lisp interpreter is a separate sibling project:
[`../sLispInterpreter`](../sLispInterpreter/README.md). Each package has its own
Lake configuration, tests, pinned model snapshot and evidence. The root
semantics project remains independent. The default target here is
`SlispCompiler`; `Main.lean` is the `slispc` executable.

Reproduce the 8086 emulator comparisons from this package with the same existing
Lean runtime and Unicorn wheel:

```sh
: "${SECTORLISP_LEAN_RUNTIME:?Set the absolute directory of an existing Lean 4.35.0-rc3 runtime}"
test -f build/unicorn-linux.whl
/usr/bin/python3.9 scripts/build.py --emulator-only
/usr/bin/python3.9 scripts/build.py --fuzz-only
```

See [commands and execution flow](docs/emulator-validation.md#commands-and-execution-flow)
for the exact environment, outputs and comparisons.

Recorded split-package jobs
`split-compiler-baseline-r1` and `split-compiler-fuzz-r1` passed 128 full fixtures,
256 model checks, 636 generated cases (502 distinct source/input pairs), and
five capacity cases. Independent validation uses
Unicorn 2.1.4, 16-bit mode, against the pinned original Sector Lisp binary.
These finite tests complement the separate `compiler_correct` theorem.

The historical archive verifier checked exact package exports, source,
dependency, report and 764 generated machine-code hashes. Its baseline/fuzz
archive and standalone receipts are historical records, rather than inputs
supplied by the current public release. Use the direct commands above to
validate the current source and the [archive guide](../docs/verification-archive.md)
for the retained public rebuild inputs. Raw AX,
heap/atom data, reader cache, ordered BIOS events and remaining input are
compared in the emulator runs; their loader and firmware profile are explicit
in the workflow below.

See [the compiler workflow](docs/emulator-validation.md),
[semantic domain](docs/semantic-domain.md), and [collected evidence](../docs/verification-archive.md#historical-records).
The compiler's 8086 simulator remains [archived](docs/archived-8086-simulator.md).
The experimental compiler-based REPL remains historical work; the tested direct
source REPL is in the sibling interpreter package. No sector-size restriction
is imposed on compiler output.
