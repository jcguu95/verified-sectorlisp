# sLispInterpreter

A direct Sector Lisp interpreter implemented in Lean, separate from the sibling
[8086 compiler](../sLispCompiler/README.md). It evaluates source through
Eval/Evlis/Evcon/Apply, dynamic bindings, car-first GC, READ and PRINT.
This package has its own Lake configuration, pinned semantics, corpus and
verification evidence. Its evaluator uses no compiler or Lean CPU simulator.
The root semantics project remains independent.

`SourceMain.lean` opens a REPL with no arguments or accepts `--eval SOURCE`,
`--fixture FILE`, and `--batch REQUESTS OUTPUT_DIRECTORY`. The default Lake
target is `SlispInterpreter`; the executable is `sectorlisp`. Multiline commands,
shared READ stdin and live PRINT output are supported. Names persist between
commands; heaps and bindings reset. ASCII is case-sensitive; numbers and
punctuation are atoms. There is no sector-size restriction.

Run validation on Linux x86-64 with Python 3.9 at `/usr/bin/python3.9`, an
existing `leanprover/lean4:v4.35.0-rc3` runtime and the existing Unicorn 2.1.4
wheel. Set `SECTORLISP_LEAN_RUNTIME` to the runtime's absolute directory and
run from this package:

```sh
: "${SECTORLISP_LEAN_RUNTIME:?Set the absolute directory of an existing Lean 4.35.0-rc3 runtime}"
test -f build/unicorn-linux.whl
/usr/bin/python3.9 scripts/source-check.py
```

See [independent verification](docs/sectorlisp-interpreter.md#independent-verification)
for the execution flow, corpus and reports.

Recorded acceptance checked 128 full fixtures, 636 generated cases (502 distinct inputs),
16 reader boundaries, 41 units, 40 semantic branches and 24 CLI/interactive
cases. The independent oracle is original Sector Lisp in Unicorn 2.1.4, 16-bit
mode. Comparisons include raw result words, heap/atom bytes, reader cache,
remaining input and ordered keyboard/printing events. The runtime and corpus
were unchanged by the split. Historical split-package job `split-interpreter-r1`
passed these checks at package export `a130faf8`, from canonical revision
`a66e2427`. These identifiers and `source-interpreter-r6` describe historical
runs; the [archive guide](../docs/verification-archive.md#historical-records)
distinguishes those records from the current public inputs.
Finite tests are not a Lean correctness proof.

The historical verifier checked 780 snapshot hashes, 20 source hashes, all
382 model hashes, corpus equality, branch coverage and CLI reports against its
receipt. The current public release retains a redacted source-interpreter
archive with SHA-256
`11866fa08ba1fcf341e4f9b3afca690997b13b6b789a5cc3143b46adcee4cccc`;
restore it with the [archive instructions](../docs/verification-archive.md#rebuild-inputs).
It supplies fixture inputs for the Wasm and browser checks. The old standalone
receipt is not included, so use the direct command above for current-source
acceptance rather than the historical receipt verifier.

See [the interpreter contract](docs/sectorlisp-interpreter.md) and
[collected evidence](../docs/verification-archive.md#historical-records). The compiler's CPU simulator is
[archived separately](../sLispCompiler/docs/archived-8086-simulator.md).
