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

Run orchestration on the local host and all Lean compute on remote host through
`the remote verification setup`. Follow `the remote verification setup` for a prepared
named session. The collected runs used
`slispcompiler-01a25b89-restore-459e11953d71992c` and project
`/path/to/verification`.
`scripts/lean` checks the pinned Lean 4.35.0-rc3 runtime before every execution;
the source dependency snapshot is recorded in `model-pins.json`.

Python on remote host is `/usr/bin/python3.9`. Unicorn is installed only in the task's
`build/oracle-python` directory. The bootstrap in `scripts/native_oracle.py`
extracts `build/unicorn-linux.whl` after verifying SHA-256
`9d6e6dea140560de4ebd8446661f7ef84a357d428c14a3ef09dacd306ec8c239`.
The tested wheel is
`unicorn-2.1.4-cp37-abi3-manylinux_2_17_x86_64.manylinux2014_x86_64.whl`.
It was downloaded from PyPI and transferred using the official adapter.
For a newly prepared project, supply that wheel at the same task-owned path
using `remote-runner connect push`; no shared Python installation is modified.
The pinned download URL is:

```text
https://files.pythonhosted.org/packages/e7/df/ded5e3684c2d7600b30cc8a7530277b8cb36644a1a9d34cade7ebb45604c/unicorn-2.1.4-cp37-abi3-manylinux_2_17_x86_64.manylinux2014_x86_64.whl
```

## Commands and execution flow

The successful split-package submissions were:

```sh
python3 scripts/sync-run.py split-compiler-baseline-r1 --emulator-only
python3 scripts/sync-run.py split-compiler-fuzz-r1 --fuzz-only
```

Those job IDs are historical. For a new run, replace them with fresh IDs:

```sh
cd ~/projects/sector-lisp-prover/sLispCompiler
python3 scripts/sync-run.py compiler-baseline-20261210-01 --emulator-only
python3 scripts/sync-run.py compiler-fuzz-20261210-01 --fuzz-only
```

The helper records a Git commit when task files changed, transfers a Git
bundle containing an exact package export, checks out that exported revision
in the task project, and submits these
commands as detached remote host jobs:

```sh
/usr/bin/python3.9 scripts/build.py --emulator-only
/usr/bin/python3.9 scripts/build.py --fuzz-only
```

`scripts/retired-run-helper` waits for terminal status and saves log/receipt files.
Submission success alone is not reported as test success. A failed assertion
or compiler failure makes the job fail.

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
compiler in one remote host process. Unicorn executes the original and compiled images
for every case; 136 cases also have explicit golden results. A discrepancy
writes a failure report containing the expression, input and error before
the job fails. There are 502 distinct source/input pairs among those 636
generated cases; the local verification report records that count separately.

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

## Collected results and evidence

| Job | Tested revision | Result |
| --- | --- | --- |
| `split-compiler-baseline-r1` | `9a3ba3e90f703c74241e9bcc87a75b107f26d6ba` | 128/128 independent baseline cases, 256/256 model checks, 5/5 capacity cases |
| `split-compiler-fuzz-r1` | `7d8096c2062089d406c9d57c4d552c0a2e3eab23` | 636/636 generated independent cases |
| `unicorn-check-r1` | `b4ceb416008e407567508321a3f67d055fc33c7e` | 128/128 independent baseline cases, 256/256 model checks, 5/5 capacity cases |
| `unicorn-fuzz-r1` | `74c1053aee36a2a8e7ca47f0540480a4f1977673` | 636/636 generated independent cases |

remote host reports are `build/emulator-check-report.json`,
`build/full-native-oracle-report.json` and `build/fuzz-emulator-report.json`.
Images/metadata are in `build/full-oracles`, `build/full-errors` and
`build/fuzz-oracles`; the generated source corpus is `build/fuzz-cases.json`.
Per-image machine-code hashes are recorded in the reports.

The new split-package archive is `evidence/split-validation-artifacts.tar.gz`,
with remote/download SHA-256
`da3d24199236398232643eea4bf2c49859199e855a671da55084807aaaa4622b`.
Its reports and receipts are retained under `evidence/split-*`. The package
README gives the exact local `verify-compiler-artifacts.py` command, which
checks the export-to-canonical-tree relationship, tested/current source hashes,
all 764 baseline/generated image hashes and the 382 pinned dependency hashes.
The baseline export is from canonical commit `a66e2427`; the generated export
is from `651eb9d0`, which only adds collected validation evidence.

To collect another completed run, use `remote-runner connect run --session SESSION --
sha256sum REMOTE_ARCHIVE` and `remote-runner connect pull --session SESSION --job-id JOB
--sha256 SHA REMOTE_ARCHIVE LOCAL_ARCHIVE`, after archiving the listed reports,
model outputs and `full-oracles`, `full-errors`, `fuzz-oracles` directories.
The jobs have null receipt artifact paths; downloads are explicitly hash-checked
and locally bound to report/receipt source identities.

The downloaded `evidence/unicorn-validation-artifacts.tar.gz` contains those
artifacts. Its remote SHA-256 is
`ef157901f6dd1db353a4dbedf89ce70eee90f9282d1bfcf2317b5b12e175ba03`.
The local verification checks that hash, tested source hashes, all exported
code hashes and the unchanged dependency snapshot. Individual reports,
complete logs, receipts and `unicorn-validation-verification.json` are retained
in `evidence/`. Working copies are extracted to ignored `build/`.

No compiler discrepancy was found in these runs. These are finite
observational tests, not a compiler correctness proof. In particular, both
machine executions use the compiler-prepared source representation; golden
tests provide additional source-level checks, while complete frontend and
representation correctness still require proof. The experimental host REPL
is excluded from this verification and has not completed acceptance testing.
