# Sector Lisp Wasm interpreter proof

Work in progress. This separate Lean 4.36.0 project uses pinned Iris-Wasm semantics and reuses our pointer representation modules. The existing 8086 proof project is unchanged.

Run `lake build SectorLispWasm` from this directory. The foundation and four transitive source revisions are pinned in `lakefile.toml`. The recorded remote host validation used an offline dependency-route overlay with identical owned Lean sources; public Git dependency fetching was not independently repeated.

The current instruction and memory results are:

- `Primitives.lean` and `Memory.lean`: actual `i32.eq`, unsigned atom comparison, finite-memory updates and i32 serialization/deserialization.
- `WordMemory.lean` and `CellMemory.lean`: actual Wasm word loads/stores, car/cdr readback, preservation of other cells and the source heap representation.
- `Execution.lean`: legal ordered executions of the two cell stores, including the original local reads and instruction continuations.
- `Binary.lean`, `AllocBody.lean` and `GuardBody.lean`: the exact 4,612 interpreter bytes and kernel-checked decoding of the actual require, tick and alloc function windows to their explicitly listed Wasm instructions.
- `AllocRefinement.lean`: instructions 19–24 of that decoded body execute the two stores and establish the new cell's heap representation, given the stated local-state and memory bounds.

- `Calls.lean`, `Guards.lean`, `Globals.lean` and `Tick.lean`: real native call frames and returns, require's successful path, exact fuel decrement/steps increment and preservation of machine memory/function tables.
- `Arithmetic.lean`, `AllocArithmetic.lean` and `AllocTail.lean`: original local address computation, pointer arithmetic, and the entire post-ensure suffix (ordered stores, count update and returned cell pointer), with source heap representation.

All 84 audited owned theorems passed kernel checking with only the standard `propext`, `Classical.choice` and `Quot.sound` axioms; see `evidence/allocation-support-proof.json` and `evidence/allocation-support-axioms.txt`. The require success and tick results include direct/native invocation, body execution and caller return. Their closure/index hypotheses must be supplied by a future module instantiation theorem. Allocation results are still fragment contracts, with explicit local-state and memory bounds.

`Decoder.lean` decodes the interpreter's supported binary syntax into Iris-Wasm's actual `Module` AST. Whole-module native evaluation succeeds, but is only a diagnostic. Complete module decoding, validation and instantiation still need formal proofs. Runtime syntax remains optional until that proof is established.

Remaining work includes composing alloc's tick/heap-limit guard/ensure prefix with its proved suffix, memory growth, full GC, READ/PRINT host behavior, mutual recursive evaluation and the final resource-bounded execution theorem. Formal interpreter correctness remains *not established*.

*Work aided by Muse Spark, Codex, Claude.*
