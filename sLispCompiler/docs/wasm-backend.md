# Sector Lisp WebAssembly backend

Status: implementation draft; no Lean build or acceptance claimed yet.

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

remote host transport first failed at 2026-12-10T13:50:01Z. The named session returned
capacity/transport failure, then inventory UNKNOWN on rediscovery. No new Lean
job was submitted or old job replayed. Source implementation continues locally
while official connection recovery is checked.
