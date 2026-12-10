# Sector Lisp WebAssembly backend

Status: remote host job `wasm-acceptance-01` succeeded. All 780 Lean-generated Wasm
programs matched the sealed Lean interpreter snapshots and freshly executed
original Sector Lisp. All 40 declared rule families and 32 additional unit/CLI
checks passed. This is finite validation, not a formal correctness proof.
The earlier runtime-only checks are recorded separately.

The backend reuses the existing case-sensitive source parser, PROGRAM lowering
and materialization. It does not evaluate source while compiling. Every known
source cell receives a Wasm function specialized for its original header;
runtime guards redirect changed cells to the current-memory evaluator. Runtime
constructed/read functions retain dynamic Eval/Evlis/Evcon/Apply support.

Lisp pointers preserve the source encoding (atoms below 32768, cells encoded as
32768 + 4 * index). Wasm physical heap storage is separate, at 65536 + 8 * index,
with two 32-bit fields per cell. Original atom-field bytes are constants, not
executed 8086 instructions. The runtime preserves car-first copying and its
deliberate duplication of shared new cells, raw atom fields, dynamic bindings,
ordered keyboard/printing effects, reader cache and raw PRINT return values.

The future proof interface compares language observations, not physical Wasm
addresses or CPU registers. Contracts and rule/error inventories are in
`SlispCompiler/Wasm/Contract.lean`. Full Wasm semantics/simulation and formal
compiler correctness remain later work. All Lean compute stays on remote host.

The initial target uses integer operations, locals/globals, structured control,
calls and a function table, linear memory, and explicit read/write/event/error
imports. Generated source-node functions and runtime fallback are both tested;
engine execution of precomputed Lisp answers is not compilation acceptance.

The emitted instruction subset is `i32.const`, `add`, `sub`, `mul`, `and`,
`or`, `shl`, `shr_u`, `eq`, `eqz`, `ne`, `lt_u`, `le_u`, `gt_u`, `ge_u`,
`ge_s`, `load`, `load8_u`, `load16_u`, `store`, `store8`; `local.get/set`,
`global.get/set`, `if`, `block`, `loop`, `br`, `br_if`, `call`, `call_indirect`,
`return`, `drop`, `unreachable`, and `memory.size/grow`. The module also uses
function signatures, one funcref table with an active element segment, exported
memory/globals, and active data segments. This inventory defines the initial
scope for a future Lean target semantics and simulation relation.

## Reproduce the compiler validation

Use the prepared named remote host session with the exact Lean 4.35.0-rc3 Linux runtime
and the genuine original Git ancestor `df2754825c17f6d3752f01e618cb147a98831be4`.
The task-owned remote project is
`/path/to/verification`.
Commit package changes first, then use a **fresh** job ID:

```sh
export SECTORLISP_REMOTE_SESSION=slispcompiler-01a25b89-restore-52348c6e445f23f7
python3 scripts/wasm-sync-run.py wasm-acceptance-fresh
```

The helper exports this package's exact Git tree with its canonical revision,
transfers verified test inputs, and submits one detached remote host job:

```sh
the remote verification setup compute submit --session "$SECTORLISP_REMOTE_SESSION" \
  --job-id wasm-acceptance-fresh \
  --project /path/to/verification \
  --kind python --work-class research -- \
  /usr/bin/python3.9 scripts/wasm-job.py
```

The remote job runs `wasm-build.py`, `wasm-check.py`, and `wasm-unit-check.py`.
It compiles `WasmMain.lean` and its exact import closure, exports 780 separate
programs, executes each program in Wasmtime 39.0.0, and compares initial source
memory and final observations with sealed remote host Lean interpreter snapshots.
It independently executes the pinned original Sector Lisp binary in Unicorn
2.1.4 (16-bit x86) for the same fixtures. No Lean 8086 simulator is required.
The 780 cases are 128 full fixtures, 636 generated cases (502 distinct), and
16 reader boundaries. Coverage must include all 40 declared rules and actual
execution of both compiled source functions and runtime-generated functions.

The Wasmtime Python wheel and Unicorn wheel are checked by SHA-256, extracted
under this project's ignored `build/` directory, and never installed globally.
Wasmtime's standard `wat2wasm` encoder converts Lean-generated text to binary;
Wasmtime then validates and executes the binary. Thus the encoder and engine
are explicit trusted dependencies, alongside the source materializer/runtime.
The interpreter snapshot archive has SHA-256
`a6224aa6f8d053ceca72b9cd613e81b915f56264ba01cafd63c0c87d58fb6b71`.

The helper collects the status, receipt, log and validation archive under
`evidence/`, and verifies the downloaded archive against its digest in the job
log. If a transport fails, preserve its job ID and inspect the existing job.
Collection alone never submits work:

```sh
python3 scripts/wasm-sync-run.py wasm-acceptance-fresh --collect-only
```

The retained successful run compiled 30 Lean modules from canonical revision
`4e94c56f1d9452146e84739ff8475412a7a7a427`, package tree
`947244bd79fad36d3c4726555805e3deec9f5ed2`, and genuine remote host package export
`c80f40e834c5399fb8738be065f7928bdedb51e3`. Its source/module/observation
archive SHA-256 is
`6918d973aaa94ca0894096345a47d125fc8018f15aa1154b318b458fbb71e389`.
The execution counters recorded 7,366 specialized source-entry calls and three
dynamic-entry calls. The final local audit matched all 435 manifest source files
to the current source, as well as validating the historical committed export.
Check the retained archive against its receipt, original Git source, 780
module/metadata/snapshot hashes and the exact source test set without Lean:

```sh
python3 scripts/verify-wasm-artifacts.py evidence/wasm-acceptance-01-artifacts.tar.gz \
  --sha256 6918d973aaa94ca0894096345a47d125fc8018f15aa1154b318b458fbb71e389 \
  --receipt evidence/wasm-acceptance-01-receipt.json \
  --export evidence/wasm-acceptance-01-export.json \
  --output evidence/wasm-verification.json
```

## Compile one program on remote host

Within an remote host compute job, after the import-closure build:

```sh
scripts/wasm-lean --run WasmMain.lean examples/first-atom.lisp build/example.wat
/usr/bin/python3.9 scripts/wasm_engine.py build/example.wat build/example.wat.json build/example.snapshot.json
```

`WasmMain` writes text plus a JSON sidecar describing initial memory and host
input. The engine runner writes `build/example.wasm` and the observed state.
Batch fixtures can supply ASCII keyboard input and explicit event-indexed
heap mutations. There is no browser DOM or WASI dependency in this backend.

## Runtime and observation contract

The module imports five functions from `sectorlisp`: `read_key` returns the
next ASCII byte or -1 for EOF; `write_byte` emits one byte immediately; `event`
records keyboard/teletype effects and applies configured fixture mutations;
`hit` records semantic rule coverage; `abort` terminates with an explicit error.
The last two are diagnostic functions. Keyboard and teletype events preserve
the original page/attribute data and their order. CR output expands to CR/LF.

Comparison includes raw result identity, the live logical heap, atom bytes,
reader cache, remaining input, emitted bytes, ordered events and termination.
The source comparison also checks collector frontier, atom frontier, source
step accounting, rule hits and rendered values where the fixture defines one.
Wasm physical addresses, native registers and engine instruction counts are
outside the language observation relation.

Source text is case-sensitive ASCII; numbers and punctuation are atoms.
There is no string-literal, comment or quote-shorthand extension. `PROGRAM`
uses the existing lowering. Dynamic scope, duplicate parameters, eager
left-to-right argument evaluation, raw atomic fields and raw PRINT results
follow the existing assembly profile. Successful finite source cases form the
original-binary differential domain; explicit resource/error tests separately
exercise the safer runtime terminals without claiming that unsafe original
machine execution has matching error semantics.

The initial module exports one `run` entry. Each comparison creates a fresh
instance. Persistent REPL sessions and browser UI integration are later work.
The module has at most 2048 memory pages (128 MiB); logical heap and atom limits
and source evaluation fuel are explicit exported globals. Engine fuel and
stack limits are separate implementation bounds, reported as engine traps.
No 512-byte compiler/module restriction applies. This finite validation is not
exhaustive enumeration of programs or a formal correctness proof.

remote host transport first failed at 2026-12-10T13:50:01Z. The named session returned
capacity/transport failure, then inventory UNKNOWN on rediscovery. Official
recovery selected verification-host. The source bundle and exact Lean 4.35.0-rc3 Linux
archive/binary were restored and verified before declaring that session READY.
The verification is retained in `evidence/wasm-recovery-verification.json`.
Old jobs were preserved without replay. The first new build found a frontend
result-type inference error; it was fixed before the successful new acceptance
job. The independent original 8086 backend and archived CPU experiment were
not changed by this work.
