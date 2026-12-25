# Standalone Lean 8086 interpreter

`SlispCompiler.X86Interpreter` loads actual machine-code artifacts and executes
the existing pinned 8086 instruction semantics. It imports the CPU and BIOS
model, not the compiler, Lisp AST, or a source evaluator. `X86Main.lean` is a
thin executable entry; Lake also declares `x86-run`. Neither this interpreter
nor the compiler has a 512-byte constraint.

## Current status

remote host job `interpreter-check-r4` passed at tested source revision
`ec8e8732dc30b0cd89940f66caa17d77771c3892`. It compiled the interpreter,
passed eleven loader/execution checks and two public CLI checks, and matched
Unicorn for 128 full Lisp cases, 636 generated cases (502 distinct source/input
pairs), five capacity images and seven raw CPU programs. The same job reran
256 compiler/model checks and all independent compiler/original comparisons.
The receipt records 156.830 seconds of compute. All Lean compute ran on remote host;
results are tested-not-proved. See the reports and receipts in
[evidence/](../../docs/verification-archive.md#historical-records).

## Loaded program and machine contract

The high code bytes come from the `.bin`; `.bin.json` supplies `code_start`,
`code_bytes`, CS (`code_segment`), data/stack segment (`segment`), low runtime
code writes, data writes, entry, exit, initial CX/DX/SP, source root and optional
heap/stack/symbol terminals. Extra compiler metadata fields are ignored. The
loader checks byte values, 16-bit fields, binary length and code-segment bounds.
It installs data first, low runtime next, high code next, then the declared BIOS
vectors and IRET stubs. Supplied overlapping regions therefore follow that
order; the compiler layout provides the required separation.

AX/BX/BP/SI/DI start at zero, CX/DX/SP at their declared values. CS comes from
the code segment, DS/ES/SS from the data segment. IP is the entry; modeled flags
are initially clear. Memory starts at zero. CPU addresses use the pinned
model's 20-bit physical wrapping and 16-bit register values. The ordinary
compiler context uses CS `0x2000`, DS/ES/SS `0x07c0`, stack below `0x8000`,
and a four-byte cons heap beginning at `0x8000`.

`load`, `step`, `terminal` and fuel-bounded `run` form the pure executable core.
The memory cache records bytes obtained from the actual instruction executor's
output; it does not substitute instruction or Lisp results. The same cache
utility is shared with the older image-based runner, whose complete baseline
must be rerun after changes to it. The source snapshot under `SectorLisp/` is
unchanged and its hashes are checked before the combined run.

## BIOS and stopping

The concrete preserving profile supports keyboard `INT 16h`, AH=00h, and video
`INT 10h`, AH=0Eh. Software INT executes the modeled FLAGS/CS/IP stack action
and loads the interrupt vector. The keyboard service consumes a processed key
and sets AX; teletype appends AL/BH/BL. Execution then reaches a real IRET byte
in segment `0xf000` and restores the return frame. Keyboard input is a supplied
string mapped to eight-bit character values with scan byte zero. Teletype
records request bytes, including control characters, not a rendered screen.

Explicit fixture mutations change declared source fields after a numbered BIOS
event. They are extra machine tests beyond the ordinary preserving firmware
profile and are resolved from the initial source cells before execution.

The monitor stops at the declared exit or heap/stack/symbol terminal only when
CS matches the declared code segment. Other outcomes include `fuel`,
`unsupported-instruction`, exhausted keyboard input, and unsupported BIOS
service/vector. EOF is an external runner terminal, not a successful Lisp
semantic result. A stop is checked before fuel is consumed, so reaching exit
with exactly the supplied instruction budget succeeds.

## Commands

Use a prepared named remote host session with the pinned runtime and task-owned Unicorn
wheel described in [emulator-validation.md](emulator-validation.md). From the
local repository, submit a fresh job through the official adapter:

```sh
cd ~/projects/sLispCompiler
python3 scripts/sync-run.py interpreter-validation-20261210-01 --interpreter-only
```

The detached compute command is:

```sh
/usr/bin/python3.9 scripts/build.py --interpreter-only
```

Within the configured remote host project, individual commands are:

```sh
/usr/bin/python3.9 scripts/build.py --check-only --interpreter-build-only
./scripts/lean --run X86Tests.lean
./scripts/lean --run X86Main.lean build/first-atom.bin build/first-atom.bin.json
./scripts/lean --run X86Main.lean PROGRAM.bin PROGRAM.bin.json INPUT.json
./scripts/lean --run X86Main.lean --batch build/interpreter-requests.json build/interpreter-results
```

For INPUT.json, `input` and `mutations` are optional. For example:

```json
{"input":"(A B) ","mutations":[]}
```

The single-program CLI prints a JSON CPU snapshot. Batch requests contain
`name`, `binary`, `metadata`, `input` and `mutations`; the batch writes one JSON
snapshot per name. Invalid input files produce exit code 1; usage errors code
2. A well-formed execution produces JSON with an explicit `status`, including
runtime terminals; consumers must inspect that status. The CLI run budget is
one million modeled instructions. Pure `run` accepts a caller-supplied budget.

## Acceptance checks

`scripts/interpreter-check.py` first builds only the interpreter/test closure,
then runs eleven loader/execution checks. These cover invalid lengths/bytes/
offsets, word and segment limits, exact-fuel exit, an unsupported instruction,
fuel exhaustion, keyboard EOF, 20-bit address wrap and a 900-byte program.

It reruns `emulator-check.py` and `fuzz-emulator.py`, regenerating all machine
artifacts at the same source revision. The independent emulator is Unicorn
2.1.4, `UC_ARCH_X86`/`UC_MODE_16`. No Lean state supplies Unicorn results.
The standalone Lean interpreter then loads those files in one batch:

| Group | Count | Comparison |
| --- | ---: | --- |
| Full Lisp corpus | 128 | Lean CPU vs compiled image in Unicorn |
| Generated corpus | 636, 502 distinct source/input pairs | Lean CPU vs compiled image in Unicorn |
| Capacity images | 5 | Same resource terminal, CPU state, data, heap and I/O as Unicorn |
| Raw CPU programs | 7 | Lean vs Unicorn plus explicit CPU expectations |
| Loader/execution checks | 11 | Pure loader/runner behavior |
| Public CLI checks | 2 | Single vs batch output; malformed metadata rejection |

The original image-based model baseline has 256 auxiliary-choice checks of the
128 fixtures. These are separately reported, not added to a count of distinct
programs. Compiler/original Sector Lisp comparisons run independently before
the standalone interpreter comparisons.

Corpus filenames containing `.lisp` are mapped to safe batch names; uniqueness
is checked before execution and reports retain the original artifact path.
Capacity runs capture Unicorn's state at the actual error monitor rather than
requiring successful-return SP/DX invariants at a resource terminal.

Raw programs cover overflow, byte/word memory access, CALL/RET and stack
balance, conditional branching, REP MOVSB, a program larger than a sector,
and transferring CS into DS before a data write. The acceptance comparisons
include all eight general registers, four segments, IP, CF/PF/ZF/SF/OF/DF,
the current DS's first 4096 bytes, live compiler heap bytes, ordered keyboard/
teletype events, remaining keys, output and preserved high code. AF is excluded
because the model permits a choice for undefined AF. The diagnostic counters
are not generally equated: Unicorn code hooks count REP iterations and the
exit hook, while Lean counts architectural steps.

Results go to `build/interpreter-check-report.json`, per-program snapshots in
`build/interpreter-results`, and `build/interpreter-unit-output.txt`. An
assertion failure makes the job fail and records the failing case when it
occurs during comparison. remote host logs and receipts belong in `evidence/`; downloaded
reports/artifacts must be hash-verified before acceptance is recorded.

## Recorded evidence and hash verification

The successful submission was:

```sh
python3 scripts/sync-run.py interpreter-check-r4 --interpreter-only
```

That ID is historical; use a fresh ID for another compute run. The full log,
status and receipt are retained in `evidence/interpreter-check-r4-*`. The
downloaded archive `evidence/interpreter-validation-artifacts.tar.gz` contains
the fresh compiler images, metadata, fixtures, all Lean CPU snapshots, raw CPU
programs, generated corpus, unit output and all four test reports. SHA-256
observed on remote host before download was
`f366bd6301fb1d1e5e19c0097c44454c2203576f715d69a64503c0203d5f088d`.

Recheck the downloaded data locally, without Lean execution:

```sh
python3 scripts/verify-interpreter-artifacts.py \
  evidence/interpreter-validation-artifacts.tar.gz \
  --sha256 f366bd6301fb1d1e5e19c0097c44454c2203576f715d69a64503c0203d5f088d \
  --receipt evidence/interpreter-check-r4-receipt.json \
  --output evidence/interpreter-verification.json
```

The verifier checks the archive hash, successful receipt, separate corpus
counts, all binary/metadata/snapshot hashes, source hashes against both the
current files and the receipt's Git revision, and the unchanged model snapshot.
It also verifies the unit output and public CLI count. The resulting JSON
records tested-not-proved and retains the ISA/boot-REPL/proof limits. Artifact
hash verification confirms evidence identity; it does not replace CPU tests.

## Scope and later proof work

This implements the pinned instruction subset used by Sector Lisp and the
compiler/runtime, with explicit unsupported outcomes for other opcodes. It is
not yet a full 8086 ISA implementation, cycle-accurate hardware, or verified
firmware. Full chip coverage can be added in separate modules with independent
raw instruction tests; the read-only snapshot must not be edited to make the
new implementation pass.

The existing image-based runner and this interpreter share CPU semantics, so
their agreement alone is not independent validation. Unicorn provides that
independent CPU check under the declared loader/BIOS profile. Comparisons cover
the specified memory regions, not every physical byte or all possible inputs.
Formal obligations remain: compiler preservation, loader establishment of the
initial relation, driver invariants, the executable core's relation to modeled
steps, and the selected BIOS/IO context. Real IO, the Lean runtime and Unicorn
remain part of the testing trust boundary. Acceptance will be marked
`tested-not-proved`; no compiler correctness proof is required in this phase.
