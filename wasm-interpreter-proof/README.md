# Sector Lisp Wasm interpreter proof

Work in progress. This separate Lean 4.36.0 project uses pinned Iris-Wasm semantics and reuses our pointer representation modules. The existing 8086 proof project is unchanged.

Run `lake build SectorLispWasm` from this directory. The foundation and four transitive source revisions are pinned in `lakefile.toml`. The recorded remote host validation used an offline dependency-route overlay with identical owned Lean sources; public Git dependency fetching was not independently repeated.

The current instruction and memory results are:

- `Primitives.lean` and `Memory.lean`: actual `i32.eq`, unsigned atom comparison, finite-memory updates and i32 serialization/deserialization.
- `WordMemory.lean` and `CellMemory.lean`: actual Wasm word loads/stores, car/cdr readback, preservation of other cells and the source heap representation.
- `Execution.lean`: legal ordered executions of the two cell stores, including the original local reads and instruction continuations.
- `Binary.lean`, `AllocBody.lean`, `GuardBody.lean` `EnsureBody.lean` and `CopyBody.lean`: the exact 4,612 interpreter bytes and kernel-checked decoding of the actual require, tick, ensure, alloc and copy function windows to their explicitly listed Wasm instructions.
- `AllocRefinement.lean`: instructions 19–24 of that decoded body execute the two stores and establish the new cell's heap representation, given the stated local-state and memory bounds.

- `Calls.lean`, `Guards.lean`, `Globals.lean` and `Tick.lean`: real native call frames and returns, require's successful path, exact fuel decrement/steps increment and preservation of machine memory/function tables.
- `Arithmetic.lean`, `AllocArithmetic.lean` and `AllocTail.lean`: original local address computation, pointer arithmetic, and the entire post-ensure suffix (ordered stores, count update and returned cell pointer), with source heap representation.

- `MemoryGrowth.lean`, `EnsureArithmetic.lean`, `Control.lean`, `EnsureGrowth.lean`, `Ensure.lean` and `EnsureResult.lean`: the complete original ensure body and native call/return, including both capacity paths, real `memory.size`/`memory.grow`, enough resulting capacity and preservation of the old source heap representation.

- `AllocGuard.lean`, `AllocEnsure.lean` and `AllocFull.lean`: the entire decoded alloc body and native call/return, including tick, unsigned heap-limit check, saved locals, address arithmetic, ensure, ordered stores, count update and returned pointer. `alloc_call_execution` also establishes the updated source heap representation; `fullAllocStore_observations` gives exact count/fuel/steps, cell memory and preserved closures/tables.

- `HostModel.lean`, `HostExecution.lean`, `HostContext.lean`, `HostNative.lean` and `HostImports.lean`: explicit normal-reply contracts for the five browser imports, actual imported calls/returns, continuation/label/native frame preservation, and finite mixed traces that correspond to Iris-Wasm’s native CTree resumption. The complete alloc proof embeds unchanged. `hit`, input consumption, output and ordered events are retained; optional configured event memory mutations are modeled explicitly.

- `CopyAtom.lean` and `CopyCall.lean`: the actual copy atom test, `hit(22)` import, pointer read and early return through the branch/function labels. `copy_atom_call` composes the entire atom path from real native invocation, including the original tick and caller return. `CopyTickContext` contains concrete closure/counter/resource hypotheses, without an assumed callee-correctness theorem. The old-pointer path is proved separately; recursive copying remains open.

- `CopyIndex.lean`, `CopyOld.lean`, `CopyOldCall.lean` and `CopyPointer.lean`: the original false atom branch, subtraction/unsigned shift/index assignment, old-index comparison, `hit(23)` and early return. `copy_old_call` includes real native invocation and tick; `copy_old_source_call` relates the machine index to the encoded source cell index, using explicit pointer/mark bounds. Recursive copy and compaction against `LogicalGc`/`HeapCollect` remain open.

- `CopyLoad.lean`, `CopyGuard.lean`, `CopyPrefix.lean`, `CopyEntry.lean`, `CopyStart.lean` and `CopyReady.lean`: original recursive-copy entry, including false early branches, `hit(24)`, index/base require, physical address calculation and both real finite-memory field loads. `copy_native_recursive_prefix` starts at actual native invocation, executes tick and reaches the first recursive call inside the original frame with both source fields saved. `copy_car_arguments_execution` reads mark/base/car in the original order. These results stop before recursive call execution; recursive copying and compaction remain open.

- `CopyReturn.lean` and `CopyAllocate.lean`: the entire actual post-recursion allocation suffix, including the saved pre-allocation count, native alloc, discarded physical result and logical pointer computation.
- `CopyRecursion.lean` and `CopyFinish.lean`: compositional helpers for the two actual call paths, saved cdr preservation, result-local updates and native return. Their recursive call-path and post-call resource premises remain explicit induction duties. They do not establish complete recursive-copy correctness.
- `CopyStaging.lean` and `CopyStageAlloc.lean`: immutable source cells below base, preadjusted fields in scratch cells, and actual native allocation/return corresponding to a logical physical-heap write. These reuse the existing renumber definition in `SectorLisp/Staging.lean`. Full recursive invariants and compaction still need proofs.

- `CopyRuntime.lean`: concrete single-module closures, global indices, finite capacity and the source/scratch memory invariant. The state supplies `CopyTickContext` and the complete `AllocContext` without assuming callee correctness. Successful source-copy bounds reuse the existing `SectorLisp/Resources.lean` theorem.
- `CopyTickState.lean`, `CopyMemoryState.lean` and `CopyAllocState.lean`: actual native tick/allocation preserve that invariant, consume one fuel unit, update steps/count and retain finite whole-page memory capacity. Allocation updates the original logical heap through the adjusted physical scratch view.
- `CopyStateEntry.lean`: the actual recursive native prefix obtains encoding, source-field loads and memory bounds from the invariant, retaining the exact first-call residual and post-tick state. Both recursive calls still require source induction.

All 219 audited owned theorems passed kernel checking with only the standard `propext`, `Classical.choice` and `Quot.sound` axioms; see `evidence/copy-runtime-support-proof.json` and `evidence/copy-runtime-support-axioms.txt`. The require success, tick, ensure and alloc results include direct/native invocation, body execution and caller return. Their closure/index hypotheses must be supplied by a future module instantiation theorem. `AllocContext` lists concrete bindings, lookups, distinct counters and resource bounds; it assumes no callee correctness. Ensure assumes whole-page i32 memory, non-overflowing page rounding and enough declared capacity. It constructs a legal finite successful execution; the semantics also permit memory-growth failure. The complete alloc proof discharges the former fragment’s saved-local and write-capacity duties; it retains explicit argument, heap representation and resource assumptions.

`Decoder.lean` decodes the interpreter's supported binary syntax into Iris-Wasm's actual `Module` AST. Whole-module native evaluation succeeds, but is only a diagnostic. Complete module decoding, validation and instantiation still need formal proofs. Runtime syntax remains optional until that proof is established.

Remaining work includes full GC, READ/PRINT host behavior, mutual recursive evaluation and the final resource-bounded execution theorem. The host contract is manually formalized from the pinned worker source; the JavaScript callbacks themselves have not been formally verified. Normal replies require output/event capacity and successful configured mutations. Abort and limit exceptions have no normal reply; post-exception effects remain outside this model. Runtime mutation indices/counts and byte arguments must satisfy the stated valid-state assumptions. Formal interpreter correctness remains *not established*.

*Work aided by Muse Spark, Codex, Claude.*
