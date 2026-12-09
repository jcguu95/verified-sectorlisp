# sLispCompiler

A Lean compiler from Sector Lisp to 16-bit 8086 machine code. All Lean builds
and executions run on remote host. The unchanged dependency snapshot is recorded in
`model-pins.json`; compiler correctness has not been proved.

The initial compiler API (`parse` and `compile`) supports primitives, COND and
static recursive functions. Its 104 implemented checks passed in collected remote host
runs. It remains available for comparison with the executable pure reference.
The expanded compiler (`Full.compile`) and its full-language test suite are
under validation; passing subset tests do not establish full-language coverage.
Use the collected job logs and receipts in `evidence/` for the actual status.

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
import closure and runs `Tests.lean`, `BiosTests.lean` and `FullTests.lean`.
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
