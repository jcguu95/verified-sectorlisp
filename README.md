# sLispCompiler

A direct Sector Lisp interpreter in Lean, alongside the earlier compiler to
16-bit 8086 machine code. All Lean builds and executions run on remote host. The unchanged
dependency snapshot is recorded in `model-pins.json`. Tests are not proofs.

The 8086 simulator experiment is [archived](docs/archived-8086-simulator.md)
while its semantics are extended elsewhere. The current task is a direct
Sector Lisp interpreter in Lean, independent of compiler and CPU execution.

## Direct Sector Lisp interpreter

`SlispInterpreter/Core.lean` evaluates source expressions directly through
Eval/Evlis/Evcon/Apply, dynamic bindings, car-first GC, READ and PRINT.
`SourceMain.lean` is its public entry. It has no compiler or CPU simulator in
the execution path and no 512-byte size requirement. Lake's default target is
`SlispInterpreter`; the executable is `sectorlisp`.

Run the complete interpreter acceptance suite from the local repository with
a fresh remote host job ID:

```sh
python3 scripts/sync-run.py sectorlisp-source-validation-01 --source-only
```

This builds only the direct interpreter's import closure, runs source unit
tests, evaluates 128 full-language fixtures and 636 seeded generated cases
(502 distinct source/input pairs), plus 16 reader boundary cases, then compares them with the pinned original
Sector Lisp binary executed in **Unicorn 2.1.4, 16-bit mode**. It also tests the
actual command-line entry and a live session with stdin kept open.
Every required semantic branch in `tests/source-coverage.json` must execute.
Comparisons cover raw result words, live heap, atom data, reader cache, remaining
input, ordered keyboard/printing events and output bytes. The compiler and
Lean 8086 simulator are not used to prepare or execute these tests.

remote host job **`source-interpreter-r6` passed** at revision **`7d47349`**: all 128
full fixtures, 636 generated cases, 16 reader boundaries, 41 unit tests,
40 required semantic branches and 24 CLI/interactive tests passed. The latter
include a session with stdin kept open. The long-name cache regression checks
Intern's raw byte lengths. These are finite tests, not a correctness proof.
See [collected evidence](evidence/README.md) and the source verification record.

Inside an remote host detached job, individual entry commands are:

```sh
./scripts/lean --run SourceMain.lean --eval '(CONS (QUOTE A) (QUOTE B))'
./scripts/lean --run SourceMain.lean --fixture FIXTURE.json
./scripts/lean --run SourceMain.lean --batch REQUESTS.json OUTPUT_DIRECTORY
```

With no arguments, `SourceMain.lean` opens a REPL. Commands may span lines;
program READ shares stdin and PRINT emits bytes immediately. Names persist,
while each command starts with a fresh heap and empty dynamic environment.
ASCII tokens are case-sensitive; numbers and punctuation are atoms. Use
`(QUOTE A)`, with no string, comment or apostrophe shorthand. PRINT preserves
the assembly profile's raw return value: `(PRINT (QUOTE EQ))` emits `EQ` and
returns raw atom word 3584, displayed as `#<raw 3584>`.

See [the direct interpreter contract and verification workflow](docs/sectorlisp-interpreter.md)
for the semantic domain, independent-oracle construction, API, host error
policies, exact commands and evidence. Earlier compiler and CPU checks below
describe the archived work and do not establish direct interpreter correctness.

## Reproduce the independent emulator checks

We use [Unicorn](https://www.unicorn-engine.org/) **2.1.4**, configured with
`UC_ARCH_X86` and `UC_MODE_16`. It executes actual compiler-produced machine
bytes and the pinned original Sector Lisp evaluator bytes independently of
the Lean instruction executor. The harness supplies BIOS keyboard/teletype
services and loads the separate code/data segments from compiler metadata.
These are checks under a specified real-mode context, not a boot-sector test.

From this repository on the local host, submit both runs through the official
remote host adapter. Use a fresh job ID for every submission:

```sh
cd ~/projects/sLispCompiler
python3 scripts/sync-run.py compiler-baseline-20261210-01 --emulator-only
python3 scripts/sync-run.py compiler-fuzz-20261210-01 --fuzz-only
```

`sync-run.py` commits task files when needed, transfers the exact Git revision,
submits detached remote host compute, and collects the terminal status, log and receipt
into `evidence/`. All Lean compilation/execution happens on remote host. It uses the
configured named session; set `SECTORLISP_REMOTE_SESSION` to another prepared session
when appropriate. The existing remote host project must have the pinned Lean runtime
and the task-owned Unicorn wheel described in
[the complete verification workflow](docs/emulator-validation.md).

The baseline run regenerates 128 images with the current compiler, executes
256 Lean model checks, then runs all 128 images in Unicorn against original
Sector Lisp; it also checks five resource terminals. The fuzz run regenerates
636 cases with seed `80861210` and compares their executions in Unicorn;
these cover 502 distinct source/input pairs, and 136 cases additionally have
golden results. Counts are reported separately rather than added together.

Both runs compare raw machine results and state, not just displayed Lisp values.
Reports on remote host are `build/emulator-check-report.json`,
`build/full-native-oracle-report.json`, and `build/fuzz-emulator-report.json`.
Downloaded reports, receipts, an artifact archive and hash verification are
in [evidence/README.md](evidence/README.md). The recorded successful jobs are
`unicorn-check-r1` and `unicorn-fuzz-r1`. Tests passing is not a correctness proof.

## Standalone Lean 8086 interpreter

The standalone Lean 8086 interpreter is implemented in
[`SlispCompiler/X86Interpreter.lean`](SlispCompiler/X86Interpreter.lean), with
the thin [`X86Main.lean`](X86Main.lean) entry. It loads `.bin` and metadata
directly, without a compiler AST, and has no 512-byte limit. remote host job
`interpreter-check-r4` passed at source revision `ec8e873`: the Lean interpreter
matched Unicorn on 128 full Lisp cases, 636 generated cases (502 distinct
source/input pairs), five capacity cases and seven raw CPU programs. Eleven
loader/execution checks and two public CLI checks also passed.

On a prepared remote host session, reproduce the combined interpreter checks with a
fresh job ID:

```sh
python3 scripts/sync-run.py interpreter-validation-20261210-01 --interpreter-only
```

This command rebuilds the standalone interpreter, runs loader/CPU tests,
reruns the 128-case compiler baseline and 636 generated cases, then compares
the file-loaded Lean CPU with Unicorn. See
[the interpreter contract and workflow](docs/lean-interpreter.md) for individual
execution commands, observations and limits. The same job reran the compiler's
256 model checks and independent Unicorn baseline. Counts overlap and are
reported separately. This is tested-not-proved and covers the instruction
subset used by the compiler/runtime, rather than the entire 8086 ISA.

Inside the configured remote host project, run a compiled artifact directly with:

```sh
./scripts/lean --run X86Main.lean PROGRAM.bin PROGRAM.bin.json INPUT.json
```

`INPUT.json` can contain `{"input":"(A B) ","mutations":[]}`. The command prints
a JSON snapshot; inspect its `status` field for exit or resource/runner errors.
The interpreter compares all eight general registers, four segments, IP,
CF/PF/ZF/SF/OF/DF, data and live heap bytes, ordered BIOS events and remaining
input. The context uses preserving keyboard/teletype BIOS services with actual
INT/IRET stack actions. Unsupported opcodes/services have explicit outcomes.

## Compiler and execution scope

The initial compiler API (`parse` and `compile`) supports primitives, COND and
static recursive functions. Its 104 implemented checks passed in collected remote host
runs. It remains available for comparison with the executable pure reference.
The expanded compiler (`Full.compile`) passed the full suite in remote host job
`full-build-r15`: 128 unique cases, 256 model checks (two auxiliary-flag choices per case),
128 independent Unicorn comparisons against the unchanged original binary,
and five native resource-capacity cases. These counts overlap the initial
suite and must not be added together. All declared rule families have cases;
finite successful tests do not establish exhaustive input coverage or a proof.
The collected log and receipt are in `evidence/`. Older subset log messages
about pending support describe that subset API, not `Full.compile`.

The current compiler was regenerated and independently checked in
`unicorn-check-r1` and `unicorn-fuzz-r1`, using Unicorn 2.1.4 in 16-bit mode.
All 128 baseline images, 256 model checks and five capacity cases passed.
Another 636 seeded generated cases passed against unchanged Sector Lisp bytes;
136 also have golden results. Comparisons include raw AX/CX/BP, live heap, atom
data, remaining input and ordered BIOS events. The firmware services use the
documented preserving profile, with explicitly marked heap-mutation fixtures
in the baseline corpus. Seed: `80861210`. See the downloaded reports
and verification record in `evidence/`; these results are tested, not proved.

`Main.lean` uses `Full.compile` and accepts `slispc INPUT.lisp OUTPUT.bin`.
Input is a case-sensitive ASCII S-expression. Numeric tokens and punctuation
are symbols; Sector Lisp has no string, comment or quote shorthand syntax.
`PROGRAM` is an optional metadata container `(PROGRAM ((F (X) BODY)...) BODY)`;
it is lowered to ordinary application of a lambda to quoted function values.
Canonical Sector Lisp expressions need no container.

The expanded runtime supports dynamic scope, anonymous and returned functions,
constructed code, recursion, QUOTE, COND, CAR, CDR, CONS, ATOM, EQ, READ and
PRINT. Static cons expressions have native blocks. Runtime-generated code uses
the original machine evaluator, which dispatches back into native blocks for
known static expressions. Changed source headers also fall back to current
memory evaluation. This is AOT compilation with a runtime evaluator, not a JIT.

The `.bin` contains the high code region. Its `.bin.json` contains entry and
terminal offsets, separate code/data segments, low runtime code writes, initial
data writes and registers. Load every region from the metadata before starting.
It is a real-mode loaded program and has no 512-byte size requirement.
Initialization requires a loader to install all metadata regions and initial
registers before starting execution at the generated entry. The execution
monitor stops at the metadata `exit` offset and reads AX and the data heap;
this is not a conventional caller/RET ABI. A bootable BIOS initialization
stub is not included.

The interactive host entry is `SlispCompiler.Repl.main`; `ReplMain.lean` only
delegates to it. Run `./scripts/lean --run ReplMain.lean` on the configured remote host,
or build the `slisp-repl` Lake executable there. Each command is compiled and
loaded into the Lean 8086 model. Enter one command per line; parentheses may
span lines. Results use explicit dotted cons notation. Program READ shares
stdin with the command reader, and PRINT emits live console output.

Atom names persist between successful commands, including names introduced by
program READ. Every command has a fresh cons heap and empty dynamic environment.
The original Sector Lisp main resets CX to SP each round and retains atom-name
storage; this host REPL follows that storage policy but has its own command
framing and display protocol. Keyboard input is ASCII and line buffered; Enter
is presented to BIOS as CR. Compilation/execution errors return to the prompt
and retain the last successful symbol table. EOF ends the session; EOF inside
READ is reported separately. Errors and recovery are host policies, not new
successful source-language rules. Context correctness remains unproved.
This experimental REPL has not completed acceptance testing; its test harness
currently has compilation errors. It is excluded from the successful compiler
emulator checks above.

For the expanded compiler, CS is `0x2000`, DS/ES/SS `0x07c0`, and DF is clear.
SP starts at `0x8000`; CX is the initial heap frontier, DX the initial dynamic
environment, BP zero, AX/SI/DI zero. Entry initializes BX to 2. The data view of
the original runtime is retained for Intern and atomic field reads; patched
runtime instructions reside only in CS. Native code occupies CS offsets
`0x1000` and above. DS atom names precede `0x1000`, the downward stack occupies
`0x4000`–`0x7fff`, and four-byte cons cells occupy `0x8000`–`0xfffb`, subject to
explicit guard reserves. Atoms are name offsets, cells are `0x8000+4*index`.
AX returns the raw result; BP retains the actual reader cache. Applications
restore DX, use original Evlis allocation order, and perform car-first GC.

The assembly profile includes behaviors that differ from modern Lisp: CAR/CDR
can read atom memory, duplicate parameters shadow in reverse binding order,
extra arguments are evaluated, and PRINT returns a raw machine word. See
`docs/semantic-domain.md` for defined source behavior, partial reads, firmware
profiles and the distinction between errors and fuel exhaustion.

`scripts/build.py`, submitted through the official remote host adapter, compiles the
import closure and runs `Tests.lean`, `BiosTests.lean`, `FullTests.lean` and
`ReplTests.lean`. The REPL driver is compared against the existing machine
runner; subprocess tests exercise the actual main, including a session whose
stdin remains open while prompts, program READ and results are exchanged.
Tests compare golden expectations, raw AX/CX/BP/environment, live heap and atom
bytes, balanced stack, preserved code, and ordered keyboard/teletype events. Mutating
BIOS fixtures are marked as additional machine tests beyond the concrete
preserving PRINT profile.
The same exported images execute against the original pinned Sector Lisp bytes
in an independent Unicorn 8086 emulator. Unicorn's Linux wheel is SHA-pinned
and task-owned; no local Lean execution or shared Python modification is needed.

`tests/SEMANTIC_MATRIX.md` and `tests/coverage.json` track every source rule
family, including raw state and I/O cases. A valid full-language form rejected
by the subset compiler never counts as a passing full-language test. Finite
tests can cover every rule family, but cannot exhaust every possible program or
replace the future correctness proof.
