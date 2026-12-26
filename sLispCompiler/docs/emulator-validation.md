# Compiler verification with Unicorn

This workflow tests the current Lean Sector Lisp compiler by executing its
8086 bytes in an existing independent emulator: Unicorn 2.1.4, using
`UC_ARCH_X86` and `UC_MODE_16`. Unicorn is available from
https://www.unicorn-engine.org/ and https://github.com/unicorn-engine/unicorn.
The Lean instruction executor does not supply Unicorn's instruction results.

The reference execution uses the original evaluator instruction prefix from
the pinned 512-byte Sector Lisp binary. Its SHA-256 is
`0d6ad163e77e89de7d0cc2eaa95136545bb28724165c60f71305a81335ead953`.
Both executions receive the same prepared source heap, atom data and initial
environment. This tests the loaded evaluator context, not the original boot
sequence or a complete interactive boot REPL.

## Environment

Run from the `sLispCompiler` package directory on Linux x86-64 with Python 3.9
at `/usr/bin/python3.9`. Set `SECTORLISP_LEAN_RUNTIME` to the absolute directory
of an existing `leanprover/lean4:v4.35.0-rc3` runtime. `scripts/lean` checks the
package toolchain and pinned Linux binary before execution. The source model
snapshot is recorded in `model-pins.json`.

The tests use Unicorn 2.1.4 and the existing input `build/unicorn-linux.whl`.
Its SHA-256 is
`9d6e6dea140560de4ebd8446661f7ef84a357d428c14a3ef09dacd306ec8c239`.
Use the supplied test inputs with the prepared Python/runtime environment.

## Commands and execution flow

From this package directory, with the runtime and test inputs already present:

```sh
: "${SECTORLISP_LEAN_RUNTIME:?Set the absolute directory of an existing Lean 4.35.0-rc3 runtime}"
test -f build/unicorn-linux.whl
/usr/bin/python3.9 scripts/build.py --emulator-only
/usr/bin/python3.9 scripts/build.py --fuzz-only
```

These commands execute the package tests directly. A compiler failure or failed
assertion returns a nonzero exit status. They write new reports for the source
being tested; the historical results below identify earlier runs.

The baseline command runs `scripts/emulator-check.py`. It compiles the
compiler/model import closure, clears old exported images, and executes
`FullTests.lean` in four shards. Each fixture is compiled by `Full.compile` and
tested in the Lean model with both auxiliary-flag choices against original
evaluator instructions and its golden expectation. It exports fresh `.bin`,
metadata and fixture files. `scripts/full_native_oracle.py` then loads and
executes those same artifacts in Unicorn, comparing compiled and original
executions. Separate capacity images must reach their expected native terminals.

The fuzz command runs `scripts/fuzz-emulator.py`. Seed `80861210` creates
636 cases covering nested primitives, conditions, finite/mutual recursion,
dynamic scope, duplicate parameters, returned/constructed functions, GC
identity and READ/PRINT. `FuzzExport.lean` compiles them with the current
compiler. Unicorn executes the original and compiled images for every case;
136 cases also have explicit golden results. A discrepancy writes a failure
report containing the expression, input and error before the command fails.
There are 502 distinct source/input pairs among those 636 generated cases;
the report records that count separately.

## Context and observations

Compiled code uses CS `0x2000`; data, stack and heap use DS/ES/SS `0x07c0`.
The loader installs the metadata's high code, low runtime code and data writes,
sets initial registers and begins at the specified entry. The reference
starts at the original Eval entry with the same prepared source/environment.
The monitor stops at each execution's declared exit and reads AX and memory.

The emulator harness supplies BIOS `INT 16h` keyboard and `INT 10h` teletype
services. It performs interrupt stack/control actions and executes IRET.
The ordinary profile preserves registers/memory except keyboard AX and event
updates. Baseline mutation fixtures additionally apply specified heap-word
updates after specified events; these are broader machine-profile tests.
This is an explicit firmware profile, not an implementation of every BIOS.

Checks include raw AX, CX/frontier, BP, every live heap byte, atom-region data,
ordered keyboard/teletype events, output bytes and remaining input. The runner
also checks stack balance, environment restoration, valid frontier encoding,
unchanged original atom bytes and preserved compiled code. Capacity cases
cover recursive stack, printer stack, cons heap, token scratch and Intern
symbol storage. Fuel exhaustion is distinguished from a native resource terminal.

## Recorded results and evidence

The following table records historical runs at the listed revisions.

| Run | Tested revision | Result |
| --- | --- | --- |
| `split-compiler-baseline-r1` | `9a3ba3e90f703c74241e9bcc87a75b107f26d6ba` | 128/128 independent baseline cases, 256/256 model checks, 5/5 capacity cases |
| `split-compiler-fuzz-r1` | `7d8096c2062089d406c9d57c4d552c0a2e3eab23` | 636/636 generated independent cases |
| `unicorn-check-r1` | `b4ceb416008e407567508321a3f67d055fc33c7e` | 128/128 independent baseline cases, 256/256 model checks, 5/5 capacity cases |
| `unicorn-fuzz-r1` | `74c1053aee36a2a8e7ca47f0540480a4f1977673` | 636/636 generated independent cases |

New run reports are `build/emulator-check-report.json`,
`build/full-native-oracle-report.json` and `build/fuzz-emulator-report.json`.
Images/metadata are in `build/full-oracles`, `build/full-errors` and
`build/fuzz-oracles`; the generated source corpus is `build/fuzz-cases.json`.
Per-image machine-code hashes are recorded in the reports.

Historical archive identifiers are `split-validation-artifacts.tar.gz`, SHA-256
`da3d24199236398232643eea4bf2c49859199e855a671da55084807aaaa4622b`,
and `unicorn-validation-artifacts.tar.gz`, SHA-256
`ef157901f6dd1db353a4dbedf89ce70eee90f9282d1bfcf2317b5b12e175ba03`.
Those hashes identify the recorded packaging. The baseline package export was
from canonical commit `a66e2427`; the generated export was from `651eb9d0`.

`scripts/verify-compiler-artifacts.py` checks an archive and its baseline/fuzz
receipts against the recorded source identities, exported image hashes and
model pins. Historical evidence remains bound to its tested source revision;
new test runs produce their own reports and source hashes.

No compiler discrepancy was found in these runs. These are finite
observational tests, not a compiler correctness proof. In particular, both
machine executions use the compiler-prepared source representation; golden
tests provide additional source-level checks, while complete frontend and
representation correctness still require proof. The experimental host REPL
is excluded from this verification and has not completed acceptance testing.
