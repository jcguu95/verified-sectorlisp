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

All Lean compute runs on remote host. From this package, reproduce acceptance using a
fresh job ID and a prepared named session:

```sh
python3 scripts/sync-run.py interpreter-validation-fresh --source-only
```

The helper exports this exact package tree as a genuine Git commit, recording
its combined-repository revision and tree hash. The small bundle depends on the
retained original source ancestor already present in the task-owned remote host checkout.
Another writer's staged files are not committed by this helper.

Acceptance checks 128 full fixtures, 636 generated cases (502 distinct inputs),
16 reader boundaries, 41 units, 40 semantic branches and 24 CLI/interactive
cases. The independent oracle is original Sector Lisp in Unicorn 2.1.4, 16-bit
mode. Comparisons include raw result words, heap/atom bytes, reader cache,
remaining input and ordered keyboard/printing events. The runtime and corpus
are unchanged by the split. New split-package job `split-interpreter-r1` passed
these checks at exact package export `a130faf8`, from canonical revision
`a66e2427`. Historical job `source-interpreter-r6` and its original tree remain
accessible through the imported Git history.
Finite tests are not a Lean correctness proof.

Verify the new package evidence locally, without Lean execution:

```sh
python3 scripts/verify-source-artifacts.py evidence/split-validation-artifacts.tar.gz \
  --sha256 a6224aa6f8d053ceca72b9cd613e81b915f56264ba01cafd63c0c87d58fb6b71 \
  --receipt evidence/split-interpreter-r1-receipt.json \
  --output evidence/split-verification.json
```

This checks 780 snapshot hashes, 20 source hashes, all 382 model hashes, corpus
equality, branch coverage and CLI reports against the successful remote host receipt.

See [the interpreter contract](docs/sectorlisp-interpreter.md) and
[collected evidence](../docs/verification-archive.md#historical-records). The compiler's CPU simulator is
[archived separately](../sLispCompiler/docs/archived-8086-simulator.md).
