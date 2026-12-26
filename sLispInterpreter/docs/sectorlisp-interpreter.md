# Direct Sector Lisp interpreter in Lean

The interpreter evaluates Sector Lisp source in Lean. It does not compile the
program, decode instructions, or run a CPU. The 8086 experiment is archived separately in the sibling compiler package.

## Implementation and semantic domain

`SlispInterpreter/Core.lean` implements Eval/Evlis/Evcon/Apply, Assoc/Pairlis,
car-first copying collection, the actual token scanner, Intern, and PrintObject/
PrintList. `Parser.lean` independently parses and materializes source, and
`API.lean` exposes fixtures and snapshots. `Interactive.lean` uses the same
evaluator with real IO; `SourceMain.lean` only calls its main.

The semantic guide is the pinned assembly profile in
`SectorLisp.AssemblyConcreteEval`, `AssemblyCarFirstGc`, `AssemblyRead`,
`AssemblyPrint` and `AsmBinding`. The model snapshot is recorded in
`model-pins.json`; its hashes are checked before the tests. The runtime imports only
`SectorLisp.GC` for Ptr/Cell and `SectorLisp.X86.Binary` for constant atom-field
bytes. Those bytes are data and are never executed. They matter because CAR/CDR
on atoms read raw fields from the original image. No architecture semantics or
compiler module is imported into the direct interpreter.

Preserved behaviors include:

- NIL returns directly; symbols look up the current dynamic environment.
- QUOTE returns its first raw argument, ignoring extra expressions. COND skips
  false predicates and evaluates only the first body of the selected clause.
  COND tail transfer does not introduce the C profile's extra collection.
- Ordinary application evaluates arguments left to right, retaining the saved
  argument tail. Extra arguments still have effects. Lambda values ignore
  their tag, bind parameters by Pairlis, and evaluate the current body with
  dynamic scope. Later duplicate parameters shadow earlier ones.
- Builtin dispatch follows the original raw tag intervals. EQ compares pointer
  identity. The collector retains old cells and copies new subtrees car first,
  deliberately duplicating shared new cells without a forwarding table.
- READ echoes every consumed key, including the final lookahead. CR echoes
  CR/LF and becomes normalized LF lookahead; BP retains the original key until
  Intern changes it to token length plus NUL. This cache can affect a later
  READ, especially after a long atom. Intern counts original bytes, including
  non-ASCII bytes introduced by BP cache, rather than their UTF-8 encoding.
  The scanner's pending byte within a READ
  is distinct from BP. Only parentheses structure lists; dots and punctuation
  are ordinary atoms.
- PRINT follows saved tails, emits byte 249 for a dotted tail, expands CR to
  CR/LF, and returns the modeled raw AX word rather than always returning NIL.

This is the finite represented assembly domain. Invalid pointers, unbound
variables, unavailable arguments, unmatched COND, input exhaustion and resource
limits produce explicit runner errors; the original unsafe machine does not
necessarily have the same error behavior. Cyclic/nonterminating computations
have fuel bounds. There is no sector-size restriction. Default evaluation fuel
and heap capacity are one million; atom storage has 32768 bytes. These are
configurable State fields, not proof assumptions.

## API and host interaction

Import `SlispInterpreter`. `prepare SOURCE STATE` returns a root pointer and
fresh materialized heap while preserving the atom table. `(eval CONSOLE ROOT
ENVIRONMENT).run STATE` returns `(Except String Ptr, State)` in the console's
monad. The state survives an error, including completed effects and Intern
operations. `silent` runs fixtures in Id; a Console IO supplies streaming
keyboard/printing callbacks for the public CLI.

The host REPL accepts one expression per command, with multiline parentheses.
Source syntax and program READ use one buffered input stream. Input is ASCII
and line buffered; LF remains LF, and supplied CR receives the original echo
normalization. PRINT writes actual output bytes and flushes them; the host
adds `=> RESULT` and prompts as its own display protocol.

Names introduced by source parsing or completed READs persist after evaluation,
including an evaluation that later errors. Parser failure retains the old
state. Each next command resets the cons heap, dynamic bindings, reader cache,
lookahead and diagnostic history. An unmatched closing parenthesis reports an
input error and recovers; EOF at the prompt exits, while EOF during READ is an
evaluation error. These are explicit host policies, rather than claims about
the original boot loop. Optional `(PROGRAM ((F (X) BODY)...) BODY)` is a host
container lowered to ordinary application of a lambda to quoted functions.

Run individual commands from the `sLispInterpreter` package directory on
Linux x86-64 with Python 3.9 at `/usr/bin/python3.9`. Set
`SECTORLISP_LEAN_RUNTIME` to the absolute directory of an existing
`leanprover/lean4:v4.35.0-rc3` runtime. The package launcher checks that pin and
the runtime binary before execution.

```sh
: "${SECTORLISP_LEAN_RUNTIME:?Set the absolute directory of an existing Lean 4.35.0-rc3 runtime}"
/usr/bin/python3.9 scripts/build.py --check-only
./scripts/lean --run SourceTests.lean
./scripts/lean --run SourceMain.lean --eval '(CONS (QUOTE A) (QUOTE B))'
```

A fixture is JSON such as:

```json
{"name":"read-list","expression":"(READ)","input":"(A B) ","result":"(A . (B . NIL))"}
```

Snapshots contain a status, raw `ax` result word, `cx` encoded heap frontier,
`bp` reader cache, all live heap bytes, atom data, events, remaining keys,
output, diagnostic steps and semantic branch hits. These are source-state
observations; they do not imply that a Lean CPU executed instructions. Inspect
`snapshot.status`: a fixture evaluation error is data in this field. Invalid
CLI, JSON or source preparation returns nonzero. Duplicate/unsafe batch names
are rejected. Result display uses dotted cons notation and `#<raw N>` for an
unnamed atom word.

## Independent verification

Use the same existing runtime and the supplied `build/unicorn-linux.whl`
input for Unicorn 2.1.4. From this package directory:

```sh
: "${SECTORLISP_LEAN_RUNTIME:?Set the absolute directory of an existing Lean 4.35.0-rc3 runtime}"
test -f build/unicorn-linux.whl
/usr/bin/python3.9 scripts/source-check.py
```

This is the direct package acceptance entry. It builds the interpreter, runs
the differential corpus and public CLI tests, and writes new reports for the
source being tested. A failed assertion returns a nonzero exit status.

`scripts/source-check.py` performs these checks:

1. Check all 382 semantic snapshot hashes and compile only the source
   interpreter's import closure.
2. Run SourceTests for tokenizer/parser boundaries, dynamic bindings, GC
   identity, raw fields, capacity/fuel/error outcomes, persistent names and
   fresh per-command state, including values larger than a sector.
3. Assemble 128 full-language fixtures directly from `tests/positive`, selected
   `tests/pending`, and the BIOS/full JSON files. Generate 636 more cases with
   seed 80861210, containing 502 distinct source/input pairs and 136 goldens.
   Add 16 reader cases for punctuation, long names, and cache lengths crossing
   token-class and low-byte boundaries. No compiler images are read or generated.
4. Evaluate each fixture directly in Lean and export its independently parsed
   initial atom/heap data. Load those data into the unchanged original Sector
   Lisp binary in Unicorn 2.1.4 (`UC_ARCH_X86`, `UC_MODE_16`). Compare result
   pointer, live heap bytes, atom data through offset 4095, BP cache, ordered
   keyboard/teletype events, remaining input and output. Goldens are additional
   checks. Original execution begins at Eval offset 409, with CS/DS/ES/SS
   0x07c0, BX 2, DX/BP 0, CX the initial heap frontier, and a return sentinel
   at 65520 below initial SP 32768. The harness supplies preserving BIOS
   keyboard/teletype services and marked heap mutations. It is a test oracle,
   with no dependency on the unfinished Lean 8086 simulator.
5. Require every semantic branch named in `tests/source-coverage.json` to have
   an actual execution hit. Test the public CLI and REPL subprocesses, including
   stdin kept open while prompts, READ/PRINT, results and commands are exchanged.
   Save reports and a complete artifact archive.

The original binary SHA-256 is
`0d6ad163e77e89de7d0cc2eaa95136545bb28724165c60f71305a81335ead953`.
The Linux Unicorn wheel is pinned to SHA-256
`9d6e6dea140560de4ebd8446661f7ef84a357d428c14a3ef09dacd306ec8c239`.
The shared initial data make this an evaluator comparison; parser/tokenizer
goldens and independent unit tests provide separate front-end checks.

New run outputs are `build/source-interpreter-report.json`,
`build/source-unit-output.txt`, `build/source-main-report.json`,
`build/source-requests.json`, `build/source-results/` and
`build/source-validation-artifacts.tar.gz`. The report records source and
snapshot hashes and the cases exercising each semantic branch. Historical
evidence is bound to its tested source revision; rerunning after a source
change produces new reports.

Passing these checks establishes tested behavior under the stated context,
with all rule families exercised. It is not a Lean correctness theorem or an
exhaustive guarantee for every possible program, heap, BIOS or input sequence.

## Recorded successful run

Historical run `source-interpreter-r6` succeeded at
`7d47349c87cb74f886120274334e6919a4bb6b2f`. All 128 full fixtures,
636 generated cases (502 distinct source/input pairs), 16 reader boundaries,
41 unit tests, 40 required semantic branches and 24 CLI/interactive checks
passed in that run. The actual-main tests included stdin kept open, READ/PRINT
input ownership, immediate prompt/result flushing, error recovery and multiline
commands. The Intern regression covered BP-generated byte 255 and checked its
byte length, raw cache and atom frontier. Counts overlap and are not added into
a unique-program count. Results are tested-not-proved.

The historical `source-validation-artifacts.tar.gz` archive contained all
780 snapshots, requests, unit output and both reports. Its recorded SHA-256 is
`359aea60584c8b2447eb2eddaefaa9fc92da07f0c52b4e94bd7256ba1f06175b`.

`scripts/verify-source-artifacts.py` checks archived snapshots, source hashes,
model pins, rule coverage and CLI results against the recorded source and
receipt. Hash verification identifies that historical evidence; the independent
verification commands above produce new execution results for the current source.

## Independent package after Git import

This directory is the `sLispInterpreter` Lean package in the combined semantics
repository; `sLispCompiler` is its sibling. The package has its own runtime
implementation, corpus, model pins and launcher.

Historical package run `split-interpreter-r1` passed the acceptance corpus,
units, branch checks and CLI tests at export `a130faf8` from canonical split
commit `a66e2427`. Its archive recorded 780 snapshots, 20 source hashes
(including the then-present package export script), and all 382 model hashes.
Those are records of that earlier package source, rather than a new test result.
