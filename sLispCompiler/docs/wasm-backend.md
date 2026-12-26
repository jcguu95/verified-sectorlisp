# Sector Lisp WebAssembly backend

Historical validation run `wasm-acceptance-01` succeeded. Its 780 Lean-generated
Wasm programs matched the sealed Lean interpreter snapshots and independently
executed original Sector Lisp. All 40 declared rule families and 32 additional
unit/CLI checks passed in that run. This is finite validation, not a formal
correctness proof. The earlier runtime-only checks are recorded separately.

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
compiler correctness remain later work.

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

Run from the `sLispCompiler` package directory on Linux x86-64 with Python 3.9
at `/usr/bin/python3.9`. Set `SECTORLISP_LEAN_RUNTIME` to the absolute directory
of an existing `leanprover/lean4:v4.35.0-rc3` runtime. `scripts/wasm-lean` checks
the package pin and runtime binary.

Use the existing test inputs `build/wasm-reference.tar.gz`,
`build/unicorn-linux.whl` and `build/wasmtime-Linux-x86_64/engine.whl`.
The reference archive contains the sealed interpreter requests and snapshots;
its recorded SHA-256 is
`11866fa08ba1fcf341e4f9b3afca690997b13b6b789a5cc3143b46adcee4cccc`.
The package runners check the pinned Unicorn 2.1.4 and Wasmtime 39.0.0 inputs.

With those inputs and the runtime already present, run the actual package scripts:

```sh
: "${SECTORLISP_LEAN_RUNTIME:?Set the absolute directory of an existing Lean 4.35.0-rc3 runtime}"
test -f build/wasm-reference.tar.gz
test -f build/unicorn-linux.whl
test -f build/wasmtime-Linux-x86_64/engine.whl
/usr/bin/python3.9 scripts/wasm-build.py
/usr/bin/python3.9 scripts/wasm-check.py
/usr/bin/python3.9 scripts/wasm-unit-check.py
```

The build compiles `WasmMain.lean` and its import closure. The acceptance runner
exports 780 programs, executes them in Wasmtime, and compares their source
observations with the sealed interpreter snapshots. It independently executes
the pinned original Sector Lisp binary in Unicorn for the same fixtures.
The cases are 128 full fixtures, 636 generated cases (502 distinct), and
16 reader boundaries. Coverage includes all 40 declared rules and execution
of both compiled source functions and runtime-generated functions.
The final script runs the additional unit/CLI checks. Any failed assertion
returns a nonzero exit status.

New reports are `build/wasm-build-report.json`, `build/wasm-report.json` and
`build/wasm-unit-report.json`. Requests and observed results are written under
`build/wasm-requests.json`, `build/wasm-results` and `build/wasm-units`.
Wasmtime's `wat2wasm` encoder converts the generated text to binary; its engine
then validates and executes that binary.

### Recorded validation

The historical successful run compiled 30 Lean modules from canonical revision
`4e94c56f1d9452146e84739ff8475412a7a7a427`, package tree
`947244bd79fad36d3c4726555805e3deec9f5ed2`, and package export
`c80f40e834c5399fb8738be065f7928bdedb51e3`. Its recorded
source/module/observation archive SHA-256 is
`82716dd1fdad830b7fabeca38cd37b2946ca49c1e1c2203dab20d867e61ab49f`.
The execution counters recorded 7,366 specialized source-entry calls and three
dynamic-entry calls. That audit matched 435 manifest source files to the tested
source revision and checked the committed export.

`scripts/verify-wasm-artifacts.py` checks archived source, snapshots, module
hashes, receipt and export metadata. These records identify that historical
run; the commands above generate new validation reports for their current source.

## Compile one program

After the import-closure build, use the existing example:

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

