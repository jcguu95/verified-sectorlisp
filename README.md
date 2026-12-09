# sLispCompiler

A compiler written in Lean for Sector Lisp, generating 16-bit 8086 machine
code. This project is separate from `../sector-lisp-prover`; the source models
in `SectorLisp/` are an unchanged snapshot recorded in `model-pins.json`.

The current milestone implements compilation and differential execution tests.
Compiler correctness has **not** been proved. Test results are qualified only
after the remote host job finishes and its log and receipt are collected.

## Input and supported language

The frontend accepts one ASCII S-expression, with full `QUOTE` syntax. Numeric
tokens are symbols, not arithmetic values. It normalizes names to uppercase and
accepts semicolon comments as frontend conveniences. Strings, quote shorthand,
and dotted input syntax are rejected.

Supported expressions are `NIL`, variables, `QUOTE`, `CAR`, `CDR`, `CONS`,
`ATOM`, `EQ`, `COND`, and statically selected named functions, including recursive
and mutually recursive calls. Arguments evaluate left to right; `COND` evaluates
only the chosen body. Only `NIL` is false. `EQ` compares pointer identity.
`CAR`/`CDR` on atoms are outside this first executable subset and produce a
runtime error rather than modeling arbitrary atomic word reads.

Named functions use an explicit input container:

```lisp
(PROGRAM
  ((FF (X)
     (COND ((ATOM X) X)
           ((QUOTE T) (FF (CAR X))))))
  (FF (QUOTE ((A) B C))))
```

`PROGRAM` is compiler metadata, **not** a Sector Lisp special form. Each
definition is encoded as lambda data in the initial environment. `Image.sourceRoot`
and `Image.initialEnvironment` identify the exact source expression and environment
for comparison with the assembly-profile evaluator. Free variables resolve in
the current calling environment, not a captured lexical environment. Duplicate
parameters, arity mismatches, and parameters shadowing a statically selected
function are rejected. Function values cannot yet escape or be called dynamically.

`READ`, `PRINT`, computed function positions and dynamic lambda values are
explicitly rejected in this milestone. These are planned extensions toward the
complete compiler, after the first milestone is validated.

## Compiler API and output

`SlispCompiler.parse : String → Result Program` constructs the AST.
`SlispCompiler.compile : Program → Layout → Result Image` produces the code,
entry and terminal offsets, initialized data writes, source representation,
symbol records and resolved label locations. Errors distinguish invalid input,
unsupported features, capacity problems and missing labels.

`Main.lean` implements `slispc INPUT.lisp OUTPUT.bin`. The `.bin` contains code
bytes only. Its `.bin.json` sidecar contains the load address, initial registers,
data writes and terminal offsets. This is a loaded real-mode program, **not a
BIOS boot sector or a DOS COM file**. It has no 512-byte size requirement and
needs a loader or emulator respecting the ABI below.

## Runtime ABI and layout

Default segment registers CS/DS/ES/SS are `0x7c0`; IP starts at the image entry.
DF is clear. The loader initializes CX to the initial heap frontier, DX to the
initial environment and SP to the stack top. AX holds expression results. DI,
SI and BP are scratch registers. BX is reserved for the stack floor; the entry
code initializes it. Applications restore DX before returning.

| Segment-relative offsets | Purpose |
| --- | --- |
| `0x0000`–`0x0fff` | Atom names, including fixed builtin offsets |
| `0x1000`–`0x3fff` | Compiler-generated code and runtime |
| `0x4000`–`0x7fff` | Downward-growing stack |
| `0x8000`–`0xfffb` | Upward-growing cons heap and GC scratch space |

Atoms encode as their name-table offsets. Cell `a` encodes as `0x8000 + 4*a`,
with CAR at offset 0 and CDR at offset 2. The representation follows the existing
8086 model. Symbol names must fit before code. Static source nodes and quoted
constants are allocated before evaluation and each quoted list occurrence has its own identity in
the explicitly defined source-heap adapter.

Each application builds its argument list in the same allocation order as
`Evlis`, then performs car-first collection and compaction at its saved mark.
This preserves the source collector's behavior of expanding some shared DAGs;
it does not replace that behavior with a sharing-preserving collector. `COND`
does not add a collection of its own. Cons allocations check capacity, and every
push/call checks stack space. Exhaustion and runtime errors terminate at explicit
image offsets. Resource contracts have not been formally proved.

Assembly labels are resolved in two passes. Conditional branches use a short
branch choosing between near jumps, avoiding a 386-only instruction. The entire
generated stream is checked by the unchanged `RuntimeCore.decode`, including
runtime code. Code/stack/symbol/heap bounds are validated before returning an
image; 16-bit layout wrapping is rejected.

## Validation on remote host

All Lean compilation and execution must run on remote host with `v4.35.0-rc3`. Follow
`the remote verification setup`; do not run local Lean or raw SSH.

`scripts/build.py` compiles the exact import closure and executes `Tests.lean`
and the CLI example. Use the project-owned `scripts/retired-check-helper` through detached
remote host compute. `scripts/lean` pins and verifies the runtime binary and configures
the project-owned output path. The initial runtime location is shared read-only
with the prover project; this project's output remains independent. If moved to
another remote host, restore the same pinned runtime and update the launcher path.

Differential tests compare native machine execution against a fuel-bounded pure
assembly-profile reference following `AssemblyConcrete.Eval`, `Evlis`, `Evcon`
and `Apply`. The reference-to-relation correspondence remains unproved. Tests
compare raw result pointers, the frontier, every live heap cell, restored
environment, balanced stack and unchanged symbols/code, as well as rendered
results. Each positive case runs with AF always false, always true and alternating.
Negative cases cover invalid syntax, unsupported forms, arity, function shadowing,
unbound variables, type errors, unmatched branches and resource bounds.

## Next stages

After the first milestone passes: add native compilation of anonymous functions
and dynamic dispatch, accept canonical Sector Lisp program forms without the
metadata container, and add `READ`/`PRINT` with explicit firmware/runtime contracts.
Then broaden differential testing before a separate compiler-correctness effort.
The current source semantics, data representation, compiler and encoder stay
separate so those later proofs can name each interface precisely.

The complete semantic test matrix is in `tests/SEMANTIC_MATRIX.md`. Pending
full-language cases are recorded in `tests/coverage.json`; subset rejection
checks do not count toward completing those cases. `BiosTests.lean` adds source
READ/PRINT baselines with explicit input and emitted-byte fixtures. Those BIOS
fixtures still require remote host verification and native compiler I/O integration.
