# Sector Lisp Wasm interpreter proof

Original binding operations now preserve allocation history. [`assoc_live`](SectorLispWasm/RepairedBindingHeapInvariant.lean) derives live lookup results from valid source heaps. [`pairlis_invariant`](SectorLispWasm/RepairedBindingHeapInvariant.lean) covers every finite original Pairlis branch, preserving the binding-before-environment write order, old cells and the full heap invariant. A live initial environment gives a live, finite represented result; parameter/argument liveness and post-Pairlis shape are derived. [`pairlis_simulation_with_heap`](SectorLispWasm/RepairedBindingHeapSimulation.lean) combines these conclusions with the complete current native14 simulation and its existing explicit physical/resource duties. Latest remote host validation: 2,895 build jobs and 428 relevant current declaration audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Full Eval/Apply invariants, actual partial atomic-field domains and interpreter correctness remain open.

Original READ now derives its own heap shape: every finite Read/ReadObject/ReadList branch preserves ordered allocation, a filled prefix, a fresh suffix and existing cells, and returns a live root. [`SourceHeap.initialized_read`](SectorLispWasm/RepairedReadHeapInvariant.lean#L113) derives a finite represented tree from the actual empty initial source heap. [`parsed_gc_exists`](SectorLispWasm/RepairedParsedHeapInvariant.lean#L10) constructs canonical source GC certificates using that derived shape, leaving mark and copied-tree space bounds explicit. It does not introduce a new browser GC call. remote host Lean validation: 2,891 build jobs and 420 relevant current declaration audits, standard axioms only; [source-bound receipt](../docs/verification-archive.md#historical-records). Global Eval/Apply heap invariants, child-certificate existence and complete interpreter correctness remain open.

The current browser runtime is 4603 bytes after the verification-discovered native28 READ lookup repair. Lean now connects this exact binary to complete decoding, validation, deterministic initialization, all accepted evaluator/printer/copier profiles and actual browser warm-up. The repaired reader covers every finite original READ branch, including cold first-scan memory growth. Four mutual source-certified Eval/Evlis/Evcon/Apply simulations now construct actual execution for all18 source-certificate branches with complete original names, exact state/results and ordered I/O; `InitializedEvaluator.certified_eval` derives their current initialized entry state. These results explicitly require source-only certificates and successful-path resource/host bounds. Certificate existence for the full original specification, original annotations, mixed-GC identity compatibility and remaining resource/failure behavior are open. Complete interpreter correctness is **not established**.

Canonical GC certificates are now constructed from finite represented trees and pure heap invariants. The original executable copier has a result whenever depth fuel suffices and its destination is fresh; exact compacted heap/root identities and tick costs then follow. `CanonicalGc.current` derives native16 execution and full evaluator state without assuming a completed GC source result or compatibility certificate. `application_certificate` constructs the ordinary Eval application certificate from the Evlis/Apply child certificates and post-Apply shape/resource invariants. The original logical GC permits both traversal orders; the runtime car-first result is proved to be one permitted result, preserving its exact pointer identities. Other order outcomes are not equated. Global child-certificate existence, primitive annotations and representation/resource invariants still remain open.

The current initialized program path now composes outer native31 READ, the exact parse-to-evaluate host boundary and native22 Eval(root,NIL). The full evaluator state, parsed heap, original/dynamic names and root come from actual one-page initialized READ; cache/pending reset and cleared output/events/rules preserve memory and accounting. Both retained source input and replacement runtime READ input are modeled. Source and evaluation observations are separated, and total fuel/steps follow the sum of the two source costs. `ParsedProgram.original_read_program` derives the READ annotation from the original specification; subsequent Eval still requires explicit source-only certificates and finite resource/host bounds. JavaScript `render()` displays the result; native PRINT remains covered within the interpreter. Full source certificate completeness, original annotations, GC identity compatibility and remaining resource/failure behavior are open.

The repair is required by the original specification: `(CONS (READ NIL) (READ NIL))` with187 ASCII `A` characters and two spaces sets cache188 after the first READ. Original lookup returns existing atom55 for the next token byte188; the old runtime incorrectly created atom666. Native28 now keeps the fast twelve-name table and then searches the original NUL-delimited image from0 instead of478. New/unknown names still append at the existing frontier.

`InternFallbackRepair.full_lookup` handles every byte token and arbitrary dynamic records with no ASCII pending restriction. `full_names_stored` supplies the complete original31+LAMBDA memory chain; `decoded` and `repaired_dynamic_entry` verify the repaired function bytes and actual suffix entry. The corpus and packaged host regressions pass. The complete current binary now decodes and validates in the existing foundation model and instantiates to a concrete data-written store.

`RepairedIntern.original_correct` and `shipped_correct` now construct the complete repaired native28 call/return with the original first-match result for every non-NUL byte token and arbitrary appended names. Creation includes actual require/copy/NUL/frontier writes; `original_representation` supplies the original old-or-one-new names and retained fast-table memory. `shipped_correct` uses the actual current allocated native28/require5 closures. Physical representations and successful-path resource bounds are explicit; no callee execution premise or ASCII restriction is introduced. `RepairedReader.read_object_simulation`, `read_list_simulation` and `read_value_reset_simulation` now cover every finite original recursive READ branch with complete names, exact state/I/O, raw cache/pending reset and actual native31 return. `shipped_read` specializes this to the current allocated reader closures; `initial_reader` derives actual configuration state and full-name memory for every accepted browser setting. `ReaderInputs` no longer requires scratch capacity before scanning. A relaxed empty-token invariant carries the actual scanner through whitespace and first append; successful source scans restore strict token capacity. The current native36 warm-up and host restoration supply the concrete reader entry state, and `ColdRead.initialized_read` derives all represented initialization duties from the actual one-page memory. Finite fuel, heap/atom output bounds, ASCII BIOS input and modeled host capacities remain explicit; Current full evaluator/printer/copier bindings and four mutual source-certified simulations are now integrated, including an initialized Eval theorem. Source certificate existence, original annotations, mixed-GC identities and remaining resource obligations remain open. Complete interpreter correctness is **not established**.

[Current source-bound repair receipt](../docs/verification-archive.md#historical-records) · [Current whole-module proof receipt](../docs/verification-archive.md#historical-records) · [Complete repaired native28 proof receipt](../docs/verification-archive.md#historical-records) · [Repaired recursive READ receipt](../docs/verification-archive.md#historical-records) · [Initialized cold READ receipt](../docs/verification-archive.md#historical-records) · [Initialized source-certified evaluator receipt](../docs/verification-archive.md#historical-records) · [Parsed program proof receipt](../docs/verification-archive.md#historical-records) · [Canonical GC certificate receipt](../docs/verification-archive.md#historical-records). Work aided by Muse Spark and Codex.

## Preserved baseline proof development

Baseline status: whole shipped-binary decoding, validation and canonical-import instantiation are proved. Actual allocated closures/indices/globals and deterministic data initialization supply READ/Eval machine state. The same initialized memory now supplies all twelve builtin names and pointer-table entries, initial ReadMemory and ASCII initial-name lookup compatibility with the original records plus LAMBDA. The concrete initial protected atomic domain now supplies source EvalMemory and its READ preservation bound. Full evaluator/printer/copier profiles and their actual entry states are now derived from the same allocation. Actual native36 execution and the explicit browser configuration/restoration model now establish the warmed evaluator state for every accepted setting. Original READ/object/list name-table projection now preserves results, exact ticks and I/O through every finite branch, with input ASCII/pending coherence explicit. Every-node evaluator metadata, shared execution invariants and original-scope source certificate/GC obligations still prevent the final interpreter theorem. Complete interpreter correctness is not established. See [the current progress tree](../progtree/interpreter-wasm.md) and [verification receipt](../docs/verification-archive.md#historical-records).


Preserved baseline interpreter: **4,604 bytes**, SHA-256 `0679bf231e798fba0bb2591eba604b67e5d989f0db18e7bb56733f90c9574d52`. `EvconRepairBinary.lean` represents these bytes and kernel-connects33 function/declaration windows. `Binary.lean` and the historical milestones below retain the earlier4,612byte module; its bytes are preserved at `evidence/legacy-interpreter-4612.wasm`. The source-incompatible Evcon require15 was removed; no other function body or memory/data/table declaration changed.


Work in progress. This separate Lean 4.36.0 project uses pinned Iris-Wasm semantics and reuses our pointer representation modules. The existing 8086 proof project is unchanged.

Run `lake build SectorLispWasm` from this directory. The foundation and four transitive source revisions are pinned in `lakefile.toml`. The recorded remote host validation used an offline dependency-route overlay with identical owned Lean sources; public Git dependency fetching was not independently repeated.

The current instruction and memory results are:

- `Primitives.lean` and `Memory.lean`: actual `i32.eq`, unsigned atom comparison, finite-memory updates and i32 serialization/deserialization.
- `WordMemory.lean` and `CellMemory.lean`: actual Wasm word loads/stores, car/cdr readback, preservation of other cells and the source heap representation.
- `Execution.lean`: legal ordered executions of the two cell stores, including the original local reads and instruction continuations.
- `Binary.lean`, `AllocBody.lean`, `GuardBody.lean` `EnsureBody.lean`, `CopyBody.lean` and `CollectBody.lean`: the exact 4,612 interpreter bytes and kernel-checked decoding of the actual require, tick, ensure, alloc, copy and collect function windows to their explicitly listed Wasm instructions.
- `AllocRefinement.lean`: instructions 19–24 of that decoded body execute the two stores and establish the new cell's heap representation, given the stated local-state and memory bounds.

- `Calls.lean`, `Guards.lean`, `Globals.lean` and `Tick.lean`: real native call frames and returns, require's successful path, exact fuel decrement/steps increment and preservation of machine memory/function tables.
- `Arithmetic.lean`, `AllocArithmetic.lean` and `AllocTail.lean`: original local address computation, pointer arithmetic, and the entire post-ensure suffix (ordered stores, count update and returned cell pointer), with source heap representation.

- `MemoryGrowth.lean`, `EnsureArithmetic.lean`, `Control.lean`, `EnsureGrowth.lean`, `Ensure.lean` and `EnsureResult.lean`: the complete original ensure body and native call/return, including both capacity paths, real `memory.size`/`memory.grow`, enough resulting capacity and preservation of the old source heap representation.

- `AllocGuard.lean`, `AllocEnsure.lean` and `AllocFull.lean`: the entire decoded alloc body and native call/return, including tick, unsigned heap-limit check, saved locals, address arithmetic, ensure, ordered stores, count update and returned pointer. `alloc_call_execution` also establishes the updated source heap representation; `fullAllocStore_observations` gives exact count/fuel/steps, cell memory and preserved closures/tables.

- `HostModel.lean`, `HostExecution.lean`, `HostContext.lean`, `HostNative.lean` and `HostImports.lean`: explicit normal-reply contracts for the five browser imports, actual imported calls/returns, continuation/label/native frame preservation, and finite mixed traces that correspond to Iris-Wasm’s native CTree resumption. The complete alloc proof embeds unchanged. `hit`, input consumption, output and ordered events are retained; optional configured event memory mutations are modeled explicitly.

- `CopyAtom.lean` and `CopyCall.lean`: the actual copy atom test, `hit(22)` import, pointer read and early return through the branch/function labels. `copy_atom_call` composes the entire atom path from real native invocation, including the original tick and caller return. `CopyTickContext` contains concrete closure/counter/resource hypotheses, without an assumed callee-correctness theorem. The old-pointer path is proved separately; complete recursive copying is proved below; complete collector execution is proved below.

- `CopyIndex.lean`, `CopyOld.lean`, `CopyOldCall.lean` and `CopyPointer.lean`: the original false atom branch, subtraction/unsigned shift/index assignment, old-index comparison, `hit(23)` and early return. `copy_old_call` includes real native invocation and tick; `copy_old_source_call` relates the machine index to the encoded source cell index, using explicit pointer/mark bounds. Complete recursive copying is proved below; complete collector refinement is proved below.

- `CopyLoad.lean`, `CopyGuard.lean`, `CopyPrefix.lean`, `CopyEntry.lean`, `CopyStart.lean` and `CopyReady.lean`: original recursive-copy entry, including false early branches, `hit(24)`, index/base require, physical address calculation and both real finite-memory field loads. `copy_native_recursive_prefix` starts at actual native invocation, executes tick and reaches the first recursive call inside the original frame with both source fields saved. `copy_car_arguments_execution` reads mark/base/car in the original order. These prefix results stop before recursive call execution; `CopyCorrect` below supplies both recursive calls. Complete collector execution is proved below.

- `CopyReturn.lean` and `CopyAllocate.lean`: the entire actual post-recursion allocation suffix, including the saved pre-allocation count, native alloc, discarded physical result and logical pointer computation.
- `CopyRecursion.lean` and `CopyFinish.lean`: compositional helpers for the two actual call paths, saved cdr preservation, result-local updates and native return. These helpers retain explicit recursive call-path and post-call resource premises. `CopyCorrect` below discharges them by source induction.
- `CopyStaging.lean` and `CopyStageAlloc.lean`: immutable source cells below base, preadjusted fields in scratch cells, and actual native allocation/return corresponding to a logical physical-heap write. These reuse the existing renumber definition in `SectorLisp/Staging.lean`. `CopyCorrect` below maintains the recursive invariant; complete collector execution is proved below.

- `CopyRuntime.lean`: concrete single-module closures, global indices, finite capacity and the source/scratch memory invariant. The state supplies `CopyTickContext` and the complete `AllocContext` without assuming callee correctness. Successful source-copy bounds reuse the existing `SectorLisp/Resources.lean` theorem.
- `CopyTickState.lean`, `CopyMemoryState.lean` and `CopyAllocState.lean`: actual native tick/allocation preserve that invariant, consume one fuel unit, update steps/count and retain finite whole-page memory capacity. Allocation updates the original logical heap through the adjusted physical scratch view.
- `CopyStateEntry.lean`: the actual recursive native prefix obtains encoding, source-field loads and memory bounds from the invariant, retaining the exact first-call residual and post-tick state. `CopyCorrect` below discharges both recursive calls by source induction.

- `CopyStateSuffix.lean` and `CopyLeaves.lean`: the two actual child paths compose with the complete allocation suffix and retained state; concrete atom/old-pointer calls supply the leaf cases.
- `CopyCorrect.lean`: **complete recursive car-first copier correctness**, from actual native invocation through both recursive calls, field-result assignments, native allocation and caller return. `copy_correct` constructs the source copier result and the exact returned renumbered pointer, preserves the logical scratch heap representation and counters, and bounds consumed machine fuel by `3 * tree.cells + 1`. Source fuel separately bounds recursion depth. `copy_correct_result` matches any existing successful source copier result by uniqueness. Preconditions include finite represented input, valid source pointer/domain encoding, concrete module bindings and sufficient initial memory/fuel/cell capacity. Complete collector correctness is proved below; full interpreter correctness remains open.

- `CollectBody.lean` and `Binary.lean`: kernel-certified decoding of the exact 107-byte collect function window, with its original entry, movement block/loop and suffix.
- `MoveWord.lean`, `MoveSnapshot.lean`, `MoveAddress.lean`, `MoveCursor.lean` and `MoveIteration.lean`: actual finite-memory car/cdr loads and stores, original address arithmetic and cursor/branch instructions. An immutable snapshot invariant preserves unread source cells and the complete moved prefix, including overlapping source/destination regions.
- `MoveControl.lean` and `MoveLoop.lean`: **complete actual forward movement loop**, constructed by induction on remaining cells. `move_block_correct` executes the original block and loop through every iteration and the real loop/block exit; it assumes no subsequent-iteration execution or correctness theorem. Memory length, globals, closures, tables and other locals are preserved.
- `MoveCompact.lean`: `move_compact_correct` connects that complete movement execution to the existing `SectorLisp.C.compactHeap` specification at the reduced allocation frontier. Scratch fields were already renumbered by copying; the mover does not adjust them again. Assumptions include mark ≤ base, physical address/capacity bounds, the concrete source/scratch memory representation and agreement of source/logical heaps below mark. Unused physical bytes remain in memory. `CollectCorrect` below supplies the entry, full copier invocation, count/root suffix and native caller return. Full interpreter correctness remains open.

- `CollectParts.lean` and `CollectEntry.lean`: original collect entry/global count save, copier argument reads, saved adjusted root and copied-cell count subtraction; the complete copier theorem supplies the helper’s actual call-path premise.
- `CollectState.lean`: the actual final count update establishes the compacted heap’s smaller logical frontier while retaining exact fuel/steps, concrete closures/globals, finite whole-page memory type/capacity, live heap representation and freshness.
- `CollectCorrect.lean`: **complete actual native collect correctness**, from invocation of runtime function 16 through full native copy, the original movement loop, final count/root suffix and caller return. `collect_body_correct` and `collect_correct` assume no recursive callee or future-iteration execution/correctness premise. They require represented valid input, concrete module bindings and finite initial resources: machine fuel at least `3 * tree.cells + 1`, source depth fuel separately, and enough cell/memory capacity.
- `CollectRefinement.lean`: `collect_refines_car_first` constructs the existing `AssemblyLisp.CarFirstHeapCollect` derivation and its erasure to the existing `C.HeapCollect` specification, with the exact adjusted root, compacted heap/frontier and resulting actual machine state. It chooses `tree.depth + 1` source fuel to match that canonical profile. `collect_refines_value` additionally proves that the returned root represents the same Lisp value in the compacted heap, assuming an ordered source heap. This reuses the original source-copy and compaction representation theorems. It does not equate arbitrary mixed-order GC results. The unchanged profile and its source dependencies were kernel-built in Lean 4.36.0; the Wasm execution is proved directly.

- `IoBody.lean` and `Binary.lean`: kernel-certified decoding of the exact shipped `emit_byte` (1819–1836), `emit_character` (1836–1872), `read_key` (1872–1935) and `put` (2463–2496) windows. The read_key body is decoded; its full execution remains open. The complete put execution is proved below.
- `OutputRuntime.lean`: concrete output/native/import closures and bindings, plus real equality/if selection and host-aware void block execution. It assumes no body execution or callee correctness.
- `EmitByte.lean`: complete actual native byte-output call/body/return, in the original order: `write_byte` then `event`. Exact output and ordered teletype event are retained; successful configured event mutations are supported explicitly.
- `EmitCharacter.lean`: complete actual native character call/body/return, including hit38/39 and the original CR branch. Ordinary characters emit once; CR emits CR then LF, each with its ordered event. This normal unchanged-store corollary assumes no configured test mutations and enough output/event capacity for the full sequence.
- `OutputRefinement.lean`: `emit_character_refines` proves equality of both actual output bytes and ordered projected requests with the existing `AssemblyPrinter.characterRequests` specification, at explicit browser page 0/color 2. Input keys/position are preserved. The unchanged PRINT specification was kernel-built in Lean 4.36.0. Glyph rendering and the JavaScript callbacks are outside this proof; PutRefinement below supplies the put/register theorem; complete object/list PRINT is proved below.

- `PutControl.lean`: actual equality/typed if selection, real result block entry/exit and unchanged constant-prefix execution.
- `PutExecution.lean`: **complete original native put invocation/body/caller return**, including the proved native emit_character call, original unsigned shift, typed CR-to-LF result branch, add/shift/or suffix and exact packed return word. PutRuntime adds the concrete function32 closure to the existing output bindings, without assuming callee correctness.
- `PutRefinement.lean`: `put_refines` relates that full actual execution to the existing `AssemblyPrinter.putCharacter` register pair and `characterRequests`. The low returned word is the pre-call DX; the high word is `0x0e00` plus the final character (LF after CR). Exact bytes and ordered events are retained, with unchanged input queue/position and machine store. Assumptions include concrete bindings, no configured test mutations and enough output/event capacity. Packed-register arithmetic is proved with kernel-checked BitVec lemmas; no native certificate axiom is used. Complete object/list PRINT is proved below.

- `PrintBody.lean` and `Binary.lean`: kernel-certified decoding of the exact shipped print_name (2496–2549), print_object (2549–2583) and print_list (2583–2673) windows, including the actual car/cdr function indices 10/11. Decoding alone does not establish the recursive executions.
- `ByteMemory.lean`: actual finite-memory `i32.load8_u`, unsigned extension, local read and saved-byte assignment. The byte is constructed from finite memory bounds, without an assumed load result.
- `PrintRuntime.lean`, `NameControl.lean` and `NamePrefix.lean`: concrete original name/tick/require closures and counter bindings; the actual native name prefix executes tick, unsigned offset guard, native require, byte load and saved local assignment, reaching the original NUL check. Exact fuel decrement/steps increment and unchanged memory/closures are retained. The non-NUL check reaches the recursive suffix; NameCorrect below supplies its complete recursive call.
- `NameRegisters.lean` and `NameEmpty.lean`: the original packed mask clears AL and preserves all other AX/DX bits. `name_empty_execution` proves the complete actual native print_name path when its first byte is NUL, including both return labels and caller return. `name_empty_refines` matches the existing `nameRegisters []` result and consumes one tick. This supplies the termination case for the complete name induction below; complete object/list PRINT is proved below.

- `NameModel.lean`: finite NameStored byte/NUL representation, its suffix invariant, exact nameWorld output/ordered-request observations and actual host-aware constant argument preservation.
- `NameArguments.lean`: original offset increment and saved register/byte reads, plus the non-NUL block exit, prepare the real put32 and name33 calls in their original order.
- `NameCorrect.lean`: **complete native print_name correctness**, including every recursive native call and caller return, proved by induction over the finite nonzero byte string. `name_correct` returns the existing `nameRegisters` result with the exact nameWorld; `name_refines` gives the existing `nameRequests` bytes and ordered projected events, unchanged input queue/position, the retained finite memory and exact fuel/steps. The original offset, full NUL-terminated name and readable capacity are explicit; offset + name.length < 32768, machine fuel ≥ name.length + 1, no configured test mutations and enough whole-output/event capacity are required. No recursive callee execution/correctness premise is assumed. Complete object/list PRINT is proved below; full interpreter correctness remains open.

- `ObjectAtom.lean`: **complete actual native print_object atom branch**, from call34 through its tick, unsigned tag check, hit34, full native name33 and original early return to the caller. `object_atom_refines` establishes the existing `PrintObject.atom` rule and exact nameRequests output/ordered events, with unchanged input/memory and name.length + 2 ticks. ObjectRuntime adds the concrete native closure/index; original name lookup, finite nonzero NUL-terminated bytes, resource/host assumptions are explicit. No object/name execution premise is assumed. The complete object/list recursion is proved below; full interpreter correctness remains open.

- `FieldBody.lean` and `Binary.lean`: kernel-certified decoding of the exact shipped decoder8 (527–552), addr9 (552–640), car10 (640–672) and cdr11 (672–704) windows. These are the actual dependencies of recursive list printing; decoding does not prove their executions.
- `DecodeGuard.lean`: complete native decoder8 invocation/body/caller return for an atom word or a four-byte-aligned cell word. The original local reads, unsigned comparison, mask/eqz/or, native require5 and final saved-word read all execute, with unchanged store. Concrete decoder/require closures and indices and the original pointer-admissibility condition are explicit; no body/callee execution premise is assumed. The complete addr/car/cdr executions are supplied below.

- `AddrCell.lean`: **complete native addr9 cell path**, including the real decoder8, subtract/unsigned shift, saved index, heap-count global read/require4 and physical-address return. `source_cell_aligned` derives the low-bit check from the original cell encoding. Concrete closures/count binding and finite pointer/count assumptions are explicit; no callee execution premise is assumed.
- `FieldCell.lean` and `FieldRefinement.lean`: **complete native car10/cdr11 cell paths**, including addr9, saved physical address, unsigned tag/typed result block, actual load32 offsets0/4 and caller return. `field_cell_refines` returns the exact existing HeapStored source CAR/CDR fields. Finite memory bounds and physical nonoverflow are explicit; the store remains unchanged.
- `HalfMemory.lean`: finite load16_u offsets0/2, unsigned two-byte extension and original local load fragments, constructed from readable memory without a load-result premise.
- `AddrAtom.lean` and `FieldAtom.lean`: **complete native addr9/car10/cdr11 atom paths**. Addr executes the original p+3 bound, both 16-bit field loads/native decoder validations and explicit early return. Car/cdr then execute their typed load16_u branch and return the exact unsigned field word. Atom-window/readable bounds and both field admissibility conditions are explicit. The store, memory and counters remain unchanged, with no host effects. Relating these atomic bytes to the source atomicFields map remains an initialization/representation duty.

- `PrintFrame.lean`, `NameCorrect.lean` and `ObjectAtom.lean`: the complete native name/atom results additionally preserve heap-count global1; previous theorem interfaces remain available. This supplies the field-read state needed during recursive PRINT.
- `ListRuntime.lean`, `ListPrefix.lean` and `ListParts.lean`: concrete list35/field bindings and a count-aware finite state; actual tick, full native CAR/CDR and saves to locals3/4 before head recursion; exact original head, cell/NIL and dotted-tail instruction fragments.
- `ListNil.lean`: complete proper-tail suffix, including both original tests, hit35, full put32 and early return through the branch/function/native frame.
- `ListHead.lean`, `ListProperAtom.lean` and `ListProperRefinement.lean`: **complete native list35 execution for a proper cell with an atom head**, with original represented heap/name, finite resources, marker output, complete object/name recursion, closing parenthesis and caller return. `list_proper_atom_refines` establishes the original `PrintList.proper` rule, exact registers and ordered requests, unchanged input/memory, preserved heap count and name.length + 3 ticks. It assumes no child execution premise. This is a leaf family, not complete recursive list PRINT.
- `ListComposition.lean`, `ObjectCellComposition.lean` and `ListDottedComposition.lean`: actual arbitrary-head, recursive cell-tail, object-cell and dotted-tail composition paths, including host calls, labels and normal/early native returns. These helpers **retain explicit child execution and post-state premises**. `PrintCorrect.lean` below discharges these child premises by the original mutual source induction.

- `PrintInvariant.lean`: static represented heap/name bytes/NUL, allocated indices and readable/encoding bounds for every recursive child, plus exact compositional output/event/input effects. `PrintSimulation.lean` states a uniform finite-resource contract over actual stores, callers and host worlds.
- `PrintHeadPhase.lean`, `PrintListCases.lean` and `PrintDottedCase.lean`: the full native list entry/head phase and the three original proper/cons/dotted cases, including real tick/fields, marker output, saved locals, native/host contexts, child resource budgets and caller returns.
- `PrintCorrect.lean`: **complete mutually recursive native object34/list35 correctness against the original finite `PrintObject`/`PrintList` semantics**. `print_object_simulation` and `print_list_simulation` construct a positive finite cost and, for every sufficiently fueled represented runtime state with enough output/event capacity, a legal actual native execution to the original caller. Packed registers, ordered character requests, input, represented heap/name memory and heap-count state are preserved; fuel consumption and steps are exact. The existing mutual source recursors supply every child run; the theorems assume no recursive callee/body execution or correctness. Explicit premises are `PrintMemory`, concrete `ListRuntimeState`/bindings, a finite source derivation, normal host replies with no test mutations and finite resource bounds. This proves object/list PRINT, not its integration with Eval/Apply, READ, module initialization or the full interpreter.

- `ReadKeyControl.lean`, `ReadKey.lean` and `ReadKeyRefinement.lean`: **complete actual native read_key25 execution and source key-step refinement**. The real host read0, saved local, signed/unsigned requires7/8, raw cache global7 write, ordered keyboard event, native character24 echo and typed CR-to-LF result are executed through to the original caller. `read_key_refines` uses the existing `AssemblyReader.keyRequests`/`keyEvents` and `normalizeEchoByte`. It proves exact output/events and one consumed input key, the zero-extended original raw `BiosKey.word` in cache, the normalized returned byte, and unchanged other globals, memory, function closures and tables. The source scan byte is explicitly zero, ASCII is at most 127, the next key is available, and normal host replies have no test mutations and enough finite output/event capacity. There is no assumed callee execution/correctness. This proves the key step, not complete READ.
- `ScanBody.lean` and `Binary.lean`: kernel-certified exact scanner26 window 1935–2043 and its listed native instructions. `ScanControl.lean` executes both actual comparison/if paths, including the two comparisons and `i32.and`, and equates their continuation conditions with the original byte scanner's decision. `ScanFinish.lean` constructs the complete terminal hit27/require9/length suffix through the original function label and caller return, under explicit saved-local/nonzero-length/terminating-condition premises. Entry tick and scratch append/growth are proved below; complete recursive scan26 is proved below; intern/list composition remains open.

- `ByteStore.lean`: actual packed `i32.store8` low-byte serialization, exact finite memory view/length and preservation of every other byte. The existing `ByteMemory.lean` load proofs are retained unchanged.
- `ScanAppendArithmetic.lean` and `ScanAppend.lean`: complete scratch-global/local address calculations, native `ensure7` call/return with original memory-growth limits, exact physical store8, length assignment and normal append-block exit. Whitespace selects the empty branch and retains memory/locals. `ScanAppendContext` supplies concrete bindings, whole-page i32 memory and explicit rounding/capacity bounds, with no callee execution/correctness premise.
- `ScratchMemory.lean` and `ScanAppendRefinement.lean`: `TokenStored` records the actual token bytes and finite readable scratch extent. Growth retains old bytes; a store at the frontier appends precisely the pending byte. `scan_append_refines` constructs actual `BrowserRun` matching the original `appendTokenByte` specification, resulting token/length and retained globals/functions/tables/old-pending local/host world. Represented heap fields are retained when the byte store is outside their physical footprint.
- `ScanEntry.lean`: actual native scanner26 invocation in its one-parameter/two-zero-local frame, successful tick, pending-global8 read and local1 save, with explicit distinct counter/pending bindings. `ScanReadPhase.lean`: the complete native key25 call followed by local2 save/global8 update. Distinct cache/pending globals retain raw versus normalized key; every other global, memory, closure, table and local is framed. The shared scanner invariant and terminal source refinement are proved below; the original recursive `scanToken` induction is proved below; complete READ remains open.

- `ScanRuntime.lean` and `ScanInvariant.lean`: one concrete scanner state tracks count, natural fuel, steps, raw cache, pending, scratch and memory with the original global indices and templates. Actual tick, append and key/pending writes preserve this state. `appendContext` derives the complete scratch/ensure/require premises from it and explicit memory bounds; `nativeEntry` constructs real scan26 entry and exact one-unit fuel consumption. No callee execution or correctness is assumed.
- `ScanTerminal.lean` and `ScanTerminalRefinement.lean`: **complete terminating native scan26 call and refinement of the existing `scanToken` stop rule**. `scan_terminal_correct` composes actual tick, append/ensure/store8, native key25, both terminating conditionals, hit27/require9 and original caller return using the shared invariant. `scan_terminal_refines` proves exact represented appended token bytes, raw BIOS cache, normalized lookahead, one consumed key, original echo/ordered events and retained count/fuel/steps/memory state. Nonzero result and terminating comparisons follow from the source stop decision and natural no-wrap bounds. Explicit premises include concrete closures, represented scratch input, finite whole-page i32 memory/growth/fuel/output/event resources, available ASCII input with scan byte zero and no test mutations. No child run is assumed. This is the terminal case, not complete recursive scanning.
- `ScanEffects.lean`: compositional exact output, ordered events and input consumption for the original consumed BIOS-key prefix, retaining the browser queue and mutation configuration.
- `ScanRepeat.lean`: real whitespace/long-token selection, hit25/26, local length read, recursive call26 and early return through both original labels. These **composition helpers retain an explicit child `BrowserRun` induction duty**; `ScanCorrect.lean` below discharges every child duty by the original source induction.

- `ScanMemory.lean`: one natural scratch/token/page budget and whole-page i32 memory invariant survive actual ensure/store8, preserving declared growth limits. `ScanPrepare.lean` handles both whitespace and nonspace append branches; `ScanPrefix.lean` constructs the complete native entry/tick/append/read prefix with exact original locals, represented token and shared runtime state.
- `ScanSource.lean`: browser/source queue suffix correspondence, actual next-key lookup and remaining input, original append length bounds and exact steps arithmetic.
- `ScanPreserves.lean`: every recursive scratch append retains all bytes below the scratch base, and hence every represented physical heap cell wholly below scratch.
- `ScanCorrect.lean` and `ScanRefinement.lean`: **complete recursive native scanner26 correctness against the existing finite `scanToken` specification**. `scan_correct` uses induction on the original key list to construct every actual recursive call and discharge both repeat helpers. `scan_refines` starts at native invocation and returns to the original caller with the exact represented token, raw BIOS cache word, normalized lookahead, remaining input, ordered echo/events and exact consumed-key fuel/steps. The shared count/memory/growth state and all bytes below scratch are retained. Explicit premises include the concrete runtime bindings/state, represented initial token, one finite scratch/token/page budget, natural fuel sufficient for the initial key queue, the exact browser/source queue suffix, source scan bytes zero and ASCII at most 127, normal replies without test mutations, and finite output/event capacity. No recursive callee/body execution or correctness is assumed. This completes scanner26; intern and the mutually recursive reader remain open.

- `EqTokenBody.lean` and `Binary.lean`: kernel-certified exact native eq_token27 window 2043–2125 from the unchanged 4612-byte interpreter.
- `EqTokenBytes.lean` and `EqTokenCursor.lean`: actual local/global address calculations, finite linear-memory load8_u, byte comparison, cursor test and increment. `EqTokenLoop.lean` constructs every iteration by induction on remaining bytes, including first-mismatch return through the four original labels and all-match normal return; no child execution is assumed.
- `EqTokenGuard.lean` and `EqTokenCorrect.lean`: **complete actual native name-comparison call27**, with two parameters and one zero local, both atom-space and NUL checks, complete comparison loop and original caller return. Concrete native/global/memory bindings, nonwrapping natural addresses and readable finite memory are explicit. The pure execution preserves the entire store and caller. `EqTokenRefinement.lean` identifies the comparison with spelling equality for equally long `NameStored` and `TokenStored` lists with a readable NUL inside atom space. `EqTokenSpelling.lean` below removes the equal-length restriction; complete intern and READ remain open.

- `EqTokenSpelling.lean`: **arbitrary-length represented spelling equality**, with explicit no-NUL bytes, name atom-space and finite-memory bounds. Short names fail at their terminating NUL; long names fail the requested-length NUL test. `ScanNames.lean` proves the existing successful source scanner preserves no-NUL tokens from a no-NUL accumulator, including [].
- `InternBody.lean` and `Binary.lean`: kernel-certified exact native intern28 window 2125–2352, including all dynamic-name and copy instructions; decoding those instructions does not prove their execution.
- `InternArithmetic.lean` and `InternControl.lean`: actual cache `length+1` assignment, four-byte builtin pointer-table load, complete eq_token call/if, loop tests/back branches, hit32 and the original four-label early return. `InternContext` supplies concrete helper/global9/memory0 bindings and one-page memory capacity, with no helper execution premise.
- `InternNames.lean`, `InternBuiltin.lean` and `InternEntry.lean`: **complete actual builtin first-match search from native call28**, including its one parameter/three zero locals, cache assignment and real block/loop opening. `InternNamesStored` explicitly relates an ordered source record suffix to the 12-entry pointer table at32768 and represented no-NUL names. Source-list induction constructs every iteration against the existing `firstInitialName`, including duplicate records: the first match returns to the caller; all misses reach the exact dynamic-name suffix with the correct locals. The search preserves memory, functions, tables, all non-cache globals, input/output/events; hit32 updates only rule bookkeeping. `intern_cache_source_word` relates the native cache to the original16-bit cache under the stated width bound. Dynamic search from478 is proved below; table/data initialization, new-name copy/NUL/frontier and complete internName/READ remain open.

- `InternNulControl.lean` and `InternNulCorrect.lean`: complete actual finite NUL byte walk, by source-name induction. Each packed load, eqz/br_if, local2 increment, back branch and two-label exit is constructed; the final frame changes only local2 to the represented terminating NUL, retaining the whole store. No next-iteration execution is assumed.
- `InternDynamicControl.lean` and `InternDynamic.lean`: actual cursor/frontier comparison, full contiguous dynamic-name first-match search, and original four-label early return. `InternDynamicStored` supplies independent no-NUL name bytes, contiguous offsets, atom-space bounds and the final frontier. Every miss executes the complete NUL walk and advances to the next record; all misses reach the exact new-name suffix with retained locals/store/world.
- `InternSearch.lean`: **complete existing-name lookup from actual native call28**, combining cache assignment, the 12-entry builtin search, assignment of478 and the complete dynamic search against the existing `firstInitialName` on the concatenated records. It returns the first match or reaches the actual new-name creation code. Both tables' representations, concrete closures/globals/memory and finite address bounds remain explicit. This proves the full search, not new-name copying or initialized agreement with the original31-entry initial table.

- `InternCopyBytes.lean`: actual scratch/global9/local1 load8_u and local2/local1 destination store8. Only the existing memory0 changes; all globals, functions and tables remain exact.
- `InternCopyControl.lean` and `InternCopyCorrect.lean`: complete actual copy-loop test/back branches/two-label exit and original block/loop opening. Induction on the remaining token constructs every byte load/store and iteration. Explicit disjoint destination/scratch, finite address/memory bounds and concrete bindings retain all remaining source bytes; no child execution is assumed. `InternCopyMemory.lean` proves exact destination spelling, finite memory length and every byte outside the written interval.
- `InternNewGuard.lean`: actual end/atom-limit and fixed32768 comparisons, i32.and and full successful native require5 invocation/return, under explicit natural no-wrap and capacity bounds.
- `InternFinish.lean` and `InternNewTail.lean`: exact final NUL store and frontier/global2 assignment; complete native copy/NUL/frontier tail returns the symbol offset to the original caller from its prepared frame. The resulting memory establishes `NameStored`, retains the whole scratch token under disjointness, and changes only the precise destination name/NUL interval. The complete creation entry, table preservation and full call are proved below.

- `InternNewEntry.lean` and `InternCreation.lean`: actual hit33, frontier/global2 read, local2 assignment, both end additions, local3 assignment, full capacity guard, copy entry, every copy/NUL store, frontier assignment and return to the original native caller. The four-local invariant is derived from the actual native frame and retained through search.
- `InternRepresentation.lean`: old spellings and builtin pointer bytes survive creation; the contiguous dynamic representation appends exactly one terminated record in its original order. Every represented physical heap field is retained because the new name lies wholly in atom space. Disjoint scratch retains the original token.
- `InternCorrect.lean`: **complete actual native intern28 correctness against the original independent `internName` specification**. `intern_correct` constructs the whole call and returns the first existing match or creates a new name, with exact memory/cache/frontier and rule bookkeeping. There is no assumed helper/body execution or correctness. Concrete runtime/table/name representations, nonwrapping widths and successful-path capacity are explicit; new-name capacity is needed only when every old name misses. `intern_result_representation` connects the resulting memory to the old-or-one-appended ordered source table. Initial module/table compatibility is still a separate obligation.

All 652 audited owned theorems passed kernel checking with only the standard `propext`, `Classical.choice` and `Quot.sound` axioms; see `evidence/intern-correct-support-proof.json` and `evidence/intern-correct-support-axioms.txt`. The require success, tick, ensure and alloc results include direct/native invocation, body execution and caller return. Their closure/index hypotheses must be supplied by a future module instantiation theorem. `AllocContext` lists concrete bindings, lookups, distinct counters and resource bounds; it assumes no callee correctness. Ensure assumes whole-page i32 memory, non-overflowing page rounding and enough declared capacity. It constructs a legal finite successful execution; the semantics also permit memory-growth failure. The complete alloc proof discharges the former fragment’s saved-local and write-capacity duties; it retains explicit argument, heap representation and resource assumptions.

`Decoder.lean` decodes the interpreter's supported binary syntax into Iris-Wasm's actual `Module` AST. Whole-module native evaluation succeeds, but is only a diagnostic. Complete module decoding, validation and instantiation still need formal proofs. Runtime syntax remains optional until that proof is established.

Remaining work includes complete READ, PRINT integration with Eval/Apply, mutual recursive evaluation and the final resource-bounded execution theorem. The host contract is manually formalized from the pinned worker source; the JavaScript callbacks themselves have not been formally verified. Normal replies require output/event capacity and successful configured mutations. Abort and limit exceptions have no normal reply; post-exception effects remain outside this model. Runtime mutation indices/counts and byte arguments must satisfy the stated valid-state assumptions. Formal interpreter correctness remains *not established*.

*Work aided by Muse Spark, Codex, Claude.*

- `ReadBody.lean` and `Binary.lean`: kernel-checked exact full-module byte slices and decoding of native read_object29, read_list30 and read_value31; no change to the 4,612-byte demo interpreter.
- `ReadControl.lean`, `ReadRuntime.lean`, `ReadInternState.lean` and `ReadEntry.lean`: actual delimiter loads/comparisons/selection, common runtime state, complete native entry/tick and retained reader frontier/limits/cache/pending.
- `ScanStoreFrame.lean` and `ReadMemoryFrame.lean`: complete scanner induction retains the globals outside fuel/steps/cache/pending, never reduces capacity, and preserves existing spellings, builtin pointers and represented heap cells below scratch. `ReadMemory` retains the ordered names and source heap across scanner and intern calls.
- `ReadObjectAtom.lean` and `ReadObjectRefinement.lean`: complete actual native object29 atomic branch and refinement of every non-opening derivation of the existing source `ReadObject`, including exact symbol/records/frontier/cache/pending and heap representation. No recursive callee execution is assumed.
- `ReadScanner.lean` and `ReadListNil.lean`: complete native scanner from a represented original reader state, projected ordered input/echo/events, and complete list30 NIL branch from native invocation through scanner/test/hit30/early caller return.

The current remote host root build passes 2273 jobs and 763 owned theorem axiom audits using only `propext`, `Classical.choice` and `Quot.sound`; no `sorryAx`. See [the reader receipt](../docs/verification-archive.md#historical-records). Supplying READ entry compatibility from Eval/Apply, Eval/Apply integration and whole-module initialization/validation/instantiation remain open. This is not a complete interpreter correctness proof.

## Integrated READ allocation and recursive-path support

- `ReadRuntime.lean` now records the two additional alloc12 locals decoded from the actual module.
- `ReadAllocation.lean` derives the complete native allocation context from shared reader state and finite memory bounds; it constructs ensure, cell stores, count update and caller return.
- `ReadAllocationMemory.lean` proves `reader_alloc_correct`: exact original source `allocState`, preserved ordered names/frontier/cache/pending, represented cons heap, finite page budget and nondecreasing memory capacity. No allocation-callee execution or correctness is assumed.
- `ReadConsControl.lean` constructs the actual saved head/tail locals, ordered allocation arguments and non-close token selection.
- `ReadConsComposition.lean` constructs the native cons suffix through allocation and original caller return. **Head and tail child executions remain explicit mutual-induction duties.**
- `ReadObjectList.lean` constructs object29 entry/tick, the opening-token comparison, hit29, actual list30 call and early caller return. **The list child execution remains an explicit mutual-induction duty.**
- `ReadListPrefix.lean` proves full native list30 entry/tick/scanner/length-save with exact source reader state, represented names/heap and ordered observations.
- `ReadListConsPrefix.lean` additionally executes the non-close comparison and reaches the original cons continuation, without a child-execution hypothesis.

All are integrated into the 2273-job, 763-theorem root audit. Complete mutual READ, read_value31 entry compatibility, Eval/Apply integration and module initialization remain open. Composition lemmas do not by themselves establish complete recursive READ.


## Uniform finite READ simulation

- `ReadCost.lean` constructs source-only finite tick certificates for every original finite `Read`, `ReadObject` and `ReadList` derivation. `ReadCostProperties.lean` erases them back to the original relations without axioms, and proves exact source input-prefix consumption, ordered I/O and monotone heap/frontier bounds.
- `ReadSimulation.lean` defines `ReaderInputs` and `ReaderResult`: common actual runtime/memory/host contracts, final source-capacity bounds, finite fuel and exact state/result/I/O postconditions. No future machine execution is an input.
- `ReadInternMemory.lean` proves interning retains page budget, capacity and the host input state. Scanner/NIL/list-prefix results also retain nondecreasing memory capacity.
- `ReadHostFrame.lean` derives input-buffer and mutation-configuration preservation from every concrete normal host reply and actual run.
- `ReadAtomSimulation.lean` and `ReadNilSimulation.lean` completely discharge the atomic and NIL source branches against the shared simulation contract.
- `ReadOpeningSimulation.lean` composes actual object29 entry/tick, opening test, hit29, list30 call and caller return from the child's **uniform list simulation**. ReadMutualCorrect now discharges the list induction hypothesis and every cons child duty; outermost read_value31 remains open.

The integrated root passes 2263 jobs and 747 standard-only theorem axiom audits. This milestone does not establish complete interpreter correctness; the [progress tree](../progtree/interpreter-wasm.md) retains all remaining duties.


## Complete mutual object/list READ

- `ReadChildResources.lean` proves original scan token bounds and derives every recursive child's finite fuel, scratch/memory capacity, valid input and remaining output/event resources from source-prefix effects and the common representation. No successful future machine state is supplied.
- `ReadConsSimulation.lean` composes actual scanner/non-close prefix, hit31, head object29, saved locals, tail list30, alloc12 and caller return, with exact source cons state/result, tick cost, represented heap/names, ordered consumed input/I/O and memory growth.
- `ReadMutualCorrect.lean` discharges all native object29/list30 recursive duties by mutual source-cost induction. `read_object_simulation` and `read_list_simulation` cover every finite original `AssemblyReader.ReadObject` and `AssemblyReader.ReadList` derivation under explicit representation and sufficient finite resources.

The 2273-job root and all 763 owned theorem axiom audits pass with standard axioms only. Outermost read_value31 pending/cache entry compatibility, Eval/Apply integration, whole-module initialization/validation/instantiation and final interpreter correctness remain open. These object/list theorems do not assert termination for arbitrary input.


## Complete native read_value31

- `ReadValueEntry.lean` proves `reader_cache_low_byte`: the actual i32 cache mask is exactly the raw source low byte, without CR normalization. `read_value_entry` constructs native call31 and its actual pending assignment. The entry contract explicitly requires `st.pending = BitVec.ofNat 8 st.eval.cache.toNat`; it does not preserve arbitrary source pending.
- `ReadValueCorrect.lean` proves `read_value_simulation` for every finite original `AssemblyReader.Read` derivation. The proof constructs reset, full scan26, mutually recursive object29/list30 and original caller return, with exact source result/state, input-prefix consumption, projected ordered I/O, tick budget and nondecreasing represented memory.
- `ReadValueSimulation` retains the explicit raw-cache/pending entry compatibility and common concrete runtime/resource contract. Supplying the entry contract from Eval/Apply and the initialized module remains separate work.

All 752 owned theorem axiom audits and the 2267-job root pass. Native READ is proved in the stated scope; full interpreter correctness remains *not established* until Eval/Apply integration and whole-module initialization/validation/instantiation are proved.


## Native Eval and Evlis NIL branches

- `EvalBody.lean` records the complete original native eval22 and evlis17 instruction bodies, including their recursive calls and table dispatch. Both bodies are kernel-decoded; `Binary.eval_decoded` and `Binary.evlis_decoded` connect them to exact byte slices of the pinned interpreter.
- `EvalNilControl.lean` executes get-local/eqz/if selection, the original hit bookkeeping and early return through both native labels.
- `EvalRuntime.lean` supplies concrete evaluator closures while retaining the existing reader/tick state. `eval_nil_correct` and `evlis_nil_correct` realize the original NIL source rules from native invocation through tick/check/hit/caller return. Heap, names, cache, pending and memory retain their represented state; fuel decreases by exactly one. No successful callee or future machine execution is supplied.

The full root passes 2273 jobs and all 763 owned theorem axiom audits with standard axioms only; see [the integration receipt](../docs/verification-archive.md#historical-records). Only NIL execution paths are proved here. Symbol, QUOTE, COND, application, complete Apply/table dispatch and whole-module initialization remain open; full interpreter correctness remains *not established*.


## Native environment lookup and binding support

- `BindingBody.lean` records the complete assoc13 and pairlis14 instructions, including guards, field reads, branch bookkeeping, both allocations and recursive calls. `Binary.assoc_decoded` and `Binary.pairlis_decoded` kernel-decode exact slices [776,866) and [866,960) of the pinned interpreter; its bytes are unchanged.
- `BindingCost.lean` derives finite source-only costs for every original `AssemblyLisp.Assoc` and `AssemblyLisp.Pairlis` derivation and erases the certificates back to those relations. These certificates contain no machine-run or callee-correctness premise. Pairlis cost also determines its exact number of bindings and allocated cells.
- `PairlisNil.lean` records exact native closures and proves `pairlis_nil_correct`: original NIL parameters return the unchanged environment through actual native invocation, tick, hit20, environment load and early caller return. Fuel decreases by one; heap, memory and represented reader state are unchanged. This proof assumes concrete runtime/state/resources, and no future callee execution.

The integrated root passes 2279 jobs and all 778 owned theorem axiom audits with standard axioms only; see [the integration receipt](../docs/verification-archive.md#historical-records). Complete recursive assoc/Pairlis and Eval/Apply integration, module initialization/validation/instantiation and final interpreter correctness remain open. Full interpreter correctness is *not established*.


## Complete native environment lookup

- `AssocMemory.lean` defines a common represented heap with allocated domain, encoded fields and physical capacity. Successful original source fetches derive cell tags and complete native car10/cdr11 execution; no callee-correctness premise is supplied.
- `BindingControl.lean` constructs the actual require5 guards, four field calls and saved locals. `AssocSelection.lean` proves represented pointer comparison, first-match hit18/early return, and miss19 with the original recursive arguments.
- `AssocCorrect.lean` proves `assoc_simulation` for every finite original successful `AssemblyLisp.Assoc` derivation. Source-cost induction constructs all recursive native calls and caller returns, with exact result/fuel/steps, unchanged linear memory, all globals outside the two tick counters, and unchanged ordered input/output/events. Concrete closures, represented heap/domain/encoding/capacity and sufficient finite fuel remain explicit. Absent bindings have no successful source derivation and are outside this theorem's domain.

All 793 owned theorem axiom audits and the 2287-job root pass with standard axioms only; see [the integration receipt](../docs/verification-archive.md#historical-records). Complete recursive Pairlis, Eval/Apply integration, initialization/validation/instantiation and the final interpreter theorem remain open. Full interpreter correctness is *not established*.


## Complete native environment extension

- `PairlisMemory.lean` derives the represented heap/domain/encoding/capacity invariant from actual memory growth and stores. Complete native alloc12 retains the source allocation, ordered names, reader globals and page budget.
- `PairlisControl.lean` constructs actual call14/tick/NIL check/hit21, both parameter/argument guards and all four field calls from successful source fetches. `PairlisAllocation.lean` saves the binding and both tails, executes the binding allocation then environment allocation, and reaches recursive call14 with the exact source arguments. Memory growth never shrinks capacity; both allocations derive the child's common invariants.
- `PairlisCorrect.lean` proves `pairlis_simulation` for every finite original `AssemblyLisp.Pairlis` derivation. Source-only cost induction discharges every recursive run and constructs the native caller return. The result and final source heap, fuel/steps, ordered names, cache/pending and no source I/O are exact. Common concrete closures/state/memory, nonwrapping encodings, sufficient finite fuel, final source allocation capacity and heap/scratch layout remain explicit. The specification's two-allocation/prepend/recurse order is retained, giving last duplicate parameter precedence.

All 806 owned theorem axiom audits and the 2295-job root pass with standard axioms only; see [the integration receipt](../docs/verification-archive.md#historical-records). Eval/Evlis/Evcon/Apply integration, raw-cache/pending READ entry compatibility, initialization/validation/instantiation and the final interpreter theorem remain open. Full interpreter correctness is *not established*.


## Complete native symbol evaluation and common fetch representation

- `EvalSymbolControl.lean` constructs actual eval22 entry/tick, NIL and unsigned-tag checks, and source arguments to assoc13. `EvalSymbol.lean` proves `eval_symbol_simulation` for every original finite successful symbol lookup. The full native path includes hit1, every assoc recursion and early return through both labels, with exact result/fuel/steps, unchanged linear memory, all globals outside tick counters and no source I/O. Concrete closures, represented heap, a nonzero encoded symbol and sufficient source-cost fuel are explicit; no future callee run is assumed.
- `EvalMemory.lean` unifies original atomic fields with real load16_u words below32768 and allocated cells with load32 fields. `EvalMemory.fields` derives both complete native car10/cdr11 invocations from the original full evaluator fetch relation, including NIL/symbol atomic fields. `EvalMemory.afterAlloc` proves actual ensure/store-cell allocation preserves every atomic field and the represented heap. This is a concrete source/memory contract; deriving the initialized atomic map and preserving it through READ/GC and the remaining evaluator branches are still open.

The root passes 2301 jobs and all 817 owned theorem axiom audits with standard axioms only; see [the integration receipt](../docs/verification-archive.md#historical-records). QUOTE/COND/application, mutual Eval/Evlis/Evcon/Apply and GC/READ/PRINT integration, table dispatch and initialization/validation/instantiation remain open. Full interpreter correctness is *not established*.


## Remaining evaluator bodies, runtime globals and exact module declarations

- `EvalCallBody.lean` records full Evcon18, Apply19, Application20 and Dynamic21 instructions; `Binary.lean` kernel-decodes exact windows1265..1353,1353..1634,1634..1671 and1671..1739. Apply uses the actual put32/print_object34 indices. Saved argument tails, post-predicate and post-Pairlis refetches, collection frontier and dynamic counter are represented explicitly; full procedure correctness remains open.
- `EvaluatorRuntime.lean` shares all concrete closures with the proved reader/Assoc/Pairlis and tracks initial-count/global11. Actual tick and dynamic11 get/add/set preserve the complete reader state. `EvalDynamicControl.dynamic_call_prefix` constructs native call21, counter increment and both complete source-derived field calls up to the exact remaining branch continuation, without assuming any successor run.
- `InterpreterLayout.lean` kernel-decodes the shipped globals212..280 and table199..203 sections. The direct interpreter declares immutable initial-count0 and one empty table. `EvalIndexControl.eval_zero_index_check` proves the actual unsigned-index check skips table dispatch under that zero value. Complete cell eval22 composition and derivation of concrete globals/closures from module instantiation are still open.

The root passes 2311 jobs and all 844 owned theorem axiom audits with standard axioms only; see [the integration receipt](../docs/verification-archive.md#historical-records). Full Eval/Evlis/Evcon/Apply, GC/READ/PRINT integration, pending/cache compatibility and whole validation/instantiation/initial representation remain open. Full interpreter correctness is *not established*.


## Complete actual QUOTE evaluation

`EvalCellControl.eval_cell_after_tick` constructs actual nonzero/tag checks, native addr9 from source allocation bounds, local2 arithmetic and zero-count table skip through native dynamic21 arguments. `EvalQuote.dynamic_quote_correct` constructs the complete dynamic21 procedure: real global11 increment, both source-derived node fields, QUOTE12 selection, hit2, actual argument car10 and original caller return.

`EvalQuoteCorrect.eval_quote_correct` composes the full actual eval22 invocation and original `AssemblyLisp.Eval.quoted` rule from the same two source fetch premises. It proves the represented result and original caller return, unchanged source Lisp state/heap, exactly one tick and dynamic increment, preserved reader/global representation and no source I/O. Concrete runtime bindings, represented memory, zero initial-count and positive fuel remain explicit; no future callee execution is assumed. Whole module initialization and the other recursive Eval/Evlis/Evcon/Apply branches remain open.

Latest root verification: 2317 jobs/854 owned theorem audits, standard axioms only. See [the receipt](../docs/verification-archive.md#historical-records). Full interpreter correctness is *not established*.


## COND/Evcon control and a checked guard obligation

`EvalCondControl.dynamic_cond_call_prefix` constructs actual dynamic21 field/counter work, the false QUOTE test, COND18 selection, hit3 and real Evcon18 transfer arguments. `EvconPrefix.evcon_test_call_prefix` constructs actual Evcon18 entry/tick/require15 and four complete field calls to predicate Eval22, under explicit non-NIL clauses.

`EvconRefetch.evcon_refetch_correct` saves/uses the current post-predicate state and overwrites the old clause with real current car/cdr reads. The selected path constructs hit7, current-clause cdr11, body car10 and actual Eval22 arguments. `EvconSkipped.evcon_skipped_call_prefix` constructs NIL predicate selection, hit8 and recursive Evcon18 arguments with the original early-return continuation. Predicate/body/skipped child execution and complete mutual source induction remain open; these are completed control prefixes, not a completed COND theorem.

`EvconGuardAudit.evcon_nil_source_exists` gives a finite original Evcon derivation with NIL clauses and an explicit atomic map; it uses neither READ nor PRINT. `evcon_nil_guard_input` shows the actual post-tick require15 receives zero for that input. The counterexample is not proved reachable from the shipped browser initial state and is not evidence of a browser bug. It establishes that finite original source evaluation alone cannot justify guard success. The final theorem must derive a reachable-state invariant or repair the check, while retaining the requested scope.

Root verification: 2327 jobs/872 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Full interpreter correctness is *not established*.


## Repaired actual Evcon runtime

`EvconRepair.evcon_repair_test_call_prefix` constructs native18 invocation/tick and all four source-derived field calls to predicate Eval22 for every represented source fetch, including NIL clauses. No non-NIL or successor execution premise is assumed. `CurrentEvaluatorRuntime` binds the repaired body in the actual function store; `EvaluatorRuntime` records its Evcon code explicitly, so QUOTE and other unchanged subproofs can be used with the current closure. The legacy guarded prefix remains under its explicit legacy-code premise.

The actual binary was rebuilt reproducibly from the pinned sealed module with only require15 removed. It passes780seeded/733live/54example/24host/19UI tests. A seeded memory regression based on the Lean source counterexample now returnsNIL in four ticks; this does not prove that synthetic state is reachable from the browser initial state. The packaged demo carries the exact repaired binary.

Root integration: 2331 jobs/911 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Full mutually recursive Eval/Evlis/Evcon/Apply correctness, source-compatible GC/READ/PRINT integration and module initialization remain open. Full interpreter correctness is *not established*.


## Actual Evlis saved-tail control

`EvlisControl.evlis_head_call_prefix` constructs native17 invocation/tick, the non-NIL branch, hit6, and both original field reads to actual head Eval22. It saves the original expression and argument tail before the head runs. `evlis_saved_tail_arguments` uses that saved tail for recursive17 in any post-head store, without re-fetching the heap. `evlis_allocation_arguments` saves the returned tail and passes saved head/returned tail to alloc12 in source order.

These proofs assume concrete runtime/state, represented original fetches and positive entry fuel; they assume no future head/tail/allocation execution. The source mutual induction must still supply those child runs, preserve shared state, and complete allocation/caller return. Full Evlis and full interpreter correctness are *not established*.

Root integration: 2333 jobs/917 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). The shipped4,604byte runtime and its existing test receipts are unchanged.


## Evlis allocation and native return composition

`EvaluatorAllocation.evaluator_alloc_correct` constructs the full actual alloc12 execution and proves its exact source heap/result, atomic fields, allocated-domain encoding, ordered names, reader globals, evaluator initial-count/dynamic bookkeeping and memory-growth budget. Only count/fuel/steps globals change; this frame follows from the actual final store, not a supplied machine post-state.

`EvlisComposition.evlis_cons_composition` connects native17 entry and the two child calls to the independently proved allocation and original caller return. It supplies the exact original Evlis.cons rule from the same source fetch/head/tail derivations. Head/tail machine runs and their post-source representation/resources remain explicit source-mutual-induction duties. Full Evlis and full interpreter correctness are *not established*.

Root integration: 2337 jobs/920 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). The runtime bytes and prior runtime test receipts are unchanged.


## Shared evaluator observations and child host resources

`EvaluationEffects.lean` keeps keyboard events and teletype requests in the same ordered source event list, with exact output bytes, projected host events, input position and unchanged buffers. Existing completed READ and PRINT observation theorems imply this common contract; host hit bookkeeping does not become a source BIOS event.

`remainingInput` derives the next child's queue compatibility from the source keyboard prefix and executed effects. `remainingRoom` derives the next child's output/event capacity from the full source budget, rather than assuming a future host post-state. `evaluation_reader_effects` bridges the original reader's source effects, actual completed observations and final input compatibility; `evaluation_evlis_effects` composes entry hit6 and both child lists in source order.

This is a proved observation/resource bridge. Full evaluator recursion must still supply each child's execution, observation proof and common source/machine state; full interpreter correctness is *not established*. Root integration: 2339 jobs/933 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes and runtime test receipts are unchanged.


## Original source event induction

`SourceTraceEffects.lean` proves that every finite original Eval/Evlis/Evcon/Apply derivation consumes exactly its event list's keyboard prefix and appends exactly its full teletype requests, retaining character/page/color data. The shared induction covers all18 source branches; it assumes only the explicitly stated READ/PRINT source observation contracts, with no child machine execution or observation premise. Original finite READ and PRINT derivations supply their respective observation contracts.

`evaluation_remaining_input` combines this source result with actual `EvaluationEffects` to derive the final browser input queue, without assuming final input compatibility. Connecting reader metadata to the evaluator's primitive interfaces, proving every child machine execution, and preserving the full shared representation remain open. Full interpreter correctness is *not established*.

Root integration: 2341 jobs/944 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes and runtime test receipts are unchanged.


## Independent PRINT costs and argument-marker execution

`PrintCost.lean` derives finite tick certificates for every original PrintObject/PrintList/PrintArguments/PrintBuiltin derivation, independently of machine memory or executions. Each certificate erases to the original source specification. Cost-indexed mutual induction constructs full actual object34/list35 simulations with that same exact cost under the existing represented-memory, concrete runtime and finite host-resource premises.

`print_arguments_cost_simulation` includes the actual put32 initial CR when arguments are NIL, then calls object34; the CR adds no tick. It retains exact requested output/events, input, mutation configuration, memory and ListRuntimeState. The Apply19 dispatch and final result decode, and full mutual evaluator correctness remain open. Every reader/evaluator global outside fuel/steps is now retained by the derived store frame described below. Full interpreter correctness is *not established*.

Root integration: 2343 jobs/955 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes and runtime test receipts are unchanged.


## PRINT preserves the shared evaluator state

`PrintStoreFrame` follows the actual store through complete name33, atom/object34, list35 and argument-marker executions. It preserves all memory instances and every global outside fuel3/steps4. The existing full `PrintSimulation` and cost-indexed simulations now return this stronger postcondition; no frame or successful future child run is an entry premise.

`EvaluatorState.afterPrint` derives retained cache/pending/scratch/frontier/limits/initial0/dynamic11 from that frame and the printer's actual final counters. `evaluation_print_arguments` constructs the real fragment and returns the full evaluator state, original printed-state memory representation, ordered source observations and store frame. The printer/evaluator views have explicit shared instance, closure-store and counter-template bindings, still to be supplied by module instantiation.

Apply19 dispatch/finaldecode, full evaluator/GC/READ integration and initialization remain open. Full interpreter correctness is *not established*.

Root integration: 2345 jobs/962 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes and runtime test receipts are unchanged.


## PRINT result decode and actual Apply dispatch

`PrintReturn.lean` proves the actual65535 mask extracts AX, constructs decoder8/require5 and its caller return, and supplies the exact typed result of the original finite PrintBuiltin certificate. Original16bit/runtime32bit result identity uses the explicit original heap-window bound of8192cells. The environment-register low-word initialization is proved for every pointer. PRINT is not assumed to return NIL.

`evaluation_print_builtin` constructs the complete primitive fragment, including optional CR, all recursive output, narrowing/decoder, full evaluator state, original memory and ordered events. `ApplyPrintDispatch.apply_print_call_prefix` independently constructs actual native19 invocation/tick and the preceding anonymous/resolve/ATOM/READ checks with both original argument reads, reaching the PRINT entry block without a future PRINT execution premise.

Connecting that entry block's actual local/register operations to the proved primitive fragment and completing the full Apply caller return remain open. Full evaluator/GC/READ integration and initialization remain open; full interpreter correctness is *not established*.

Root integration: 2349 jobs/976 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes and runtime test receipts are unchanged.

## Complete actual Apply19 PRINT branch

`ApplyPrintLocal.lean` executes the original local register packing and optional CR branch, saving the actual native32 result in local9. The complete local argument/object34 execution is constructed from every finite original PrintArguments certificate, including all recursive object/list children and exact state/frame/ordered output preservation.

`ApplyPrintCorrect.apply_print_correct` composes native19 entry/tick, every preceding dispatch check, both unconditional argument field reads, hit17, local packet initialization, optional CR, object/list output, low16 mask, decoder8/require5 and both return labels to the original caller. It retains the original represented result and memory, full evaluator state, ordered events and exact fuel/steps. `apply_print_refines` obtains a positive finite budget from every original PrintBuiltin derivation; no cost certificate or recursive machine execution is an input premise.

Explicit premises include the original source argument fetch, EvalMemory/PrintMemory, concrete common evaluator/printer instance and closures, normal host output/event capacity and the original next ≤ 8192 heap window for16-bit result narrowing. Whole module instantiation must still derive those concrete bindings and initialized representation. This completes the PRINT28 branch of Apply19; full Eval/Evlis/Evcon/Apply mutual recursion, READ/GC integration and final interpreter initialization/execution remain open. Full interpreter correctness is *not established*.

Root integration: 2353 jobs/986 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes and prior runtime tests are unchanged.

## Complete actual Apply CAR, CDR and ATOM branches

`ApplyLowControl.lean` derives the original dispatch window and exact CAR tag from `builtinKind`, while retaining all CDR interval tags, including noncanonical low symbols. It executes both preceding anonymous/resolve checks and the unconditional argument field reads. `ApplyFieldCorrect.apply_low_call_prefix` constructs the shared native19 invocation/tick and saves locals6/7.

`apply_car_correct` and `apply_cdr_correct` construct every instruction from native19 invocation to the original caller, including all preceding tag checks, hit14/hit15 and complete field10/field11 calls. `ApplyAtomCorrect.apply_atom_correct` additionally executes the original unsigned tag test and typed truth-or-NIL result block. Each theorem retains the exact original result, full evaluator/reader state and one-tick counters, unchanged memory and no source I/O. The same exact fetch premises construct the original source Apply rules.

These results assume the concrete EvaluatorRuntime/State and EvalMemory, positive fuel, caller instance binding and the original source dispatch/fetches. They assume no successor execution or final state and introduce no canonical CDR-tag restriction. EQ, CONS, READ primitive linkage, resolve/anonymous recursion, shared mutual evaluation and whole module initialization remain open. Full interpreter correctness is *not established*.

Root integration: 2359 jobs/1003 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes and runtime tests are unchanged.

## Complete actual Apply EQ and CONS branches

`ApplyLateControl.lean` derives CONS42 and every original EQ43..49 interval tag, executes all earlier dispatch checks, and constructs both unconditional argument fetches. The second fetch includes native car10, saved local8, native cdr11 and its discarded result. No canonical EQ-tag restriction is introduced.

`ApplyEqCorrect.apply_eq_correct` constructs complete native19 entry/tick, both fetches, hit11, actual pointer equality, typed truth-or-NIL result and normal caller return. Exact source result, full evaluator/reader state, unchanged memory, one tick and no source I/O are retained.

`ApplyConsCorrect.apply_cons_correct` constructs complete native19 entry/tick, both fetches, hit12, actual alloc12, memory growth/stores and both early-return labels. The independent allocator proof supplies its run and all postconditions: exact original heap/result, full evaluator state, names/pages, memory capacity, pointer encoding and two ticks. No allocation success, future execution or post-state is assumed. The same original fetches supply the EQ and CONS source Apply rules.

Explicit CONS premises include concrete runtime/representation, at least two ticks, available heap space, reader name/page representation and physical heap/scratch layout. READ primitive metadata/cache linkage, resolve/anonymous recursion, complete shared source induction and actual module initialization remain open. Full interpreter correctness is *not established*.

Root integration: 2365 jobs/1017 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes and runtime tests are unchanged.

## Actual READ entry for arbitrary old pending

`ReadValueReset.read_value_reset_entry` constructs the actual native31 invocation, cache low-byte mask and pending8 assignment for any old pending, ending at the real scanner/object body. The assignment derives the new ReadRuntimeState and retains evaluator initial0/dynamic11; memory, closures, all other reader globals and counters are unchanged.

`ReadValueResetCorrect.read_value_body_cost_simulation` constructs every scanner/object/list child from a finite original READ derivation. `ReaderInputs.afterPendingReset` derives its entry resources from the original state. `read_value_reset_simulation` composes the real prefix once, the complete body and normal caller return, with exact original result/state/cost/memory/pages and ordered I/O. The old theorem requiring pending=raw low-byte(cache) is retained, but this new full native31 theorem allows arbitrary old pending. Its source Read starts at `readRawState`, the raw-cache metadata boundary; this does not change the original Read relation.

Complete reader preservation of evaluator globals0/11, source metadata linkage at Apply READ23, original31/runtime12 initial name compatibility, shared evaluator induction and whole module initialization remain open. Full interpreter correctness is *not established*.

Root integration: 2369 jobs/1024 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes and runtime tests are unchanged.

## Complete reader global frame and evaluator state

`ReadFrame.ReaderStoreFrame` confines complete READ writes to heap count1, atom frontier2, fuel3, steps4, cache7 and pending8. The actual scanner frame, complete intern store and allocation store derive this property. Object/list mutual source induction composes it across every recursive child; both native31 theorems return it, including the arbitrary-old-pending reset theorem. No execution-frame premise was added to the complete reader simulation.

`EvaluatorReadState.afterRead` derives initial0 and dynamic11 from that frame and combines them with the actual final reader state. `evaluator_read_correct` constructs complete native31, all scanner/object/list children and caller return with the full evaluator state, exact source result/cost, heap/names/pages/capacity, ordered I/O and remaining input.

Full EvalMemory preservation through READ (atomic fields, allocated domain, encodable children and physical fetch capacities), Apply READ23/source metadata linkage, initial name compatibility, shared evaluator induction and actual module initialization remain open. Full interpreter correctness is *not established*.

Root integration: 2373 jobs/1032 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes and runtime tests are unchanged.

## READ source invariants and allocated-cell representation

`ReadSourceInvariant` proves by mutual induction over every original finite READ/object/list source-cost branch that the allocated domain, encoded stored children, encoded name offsets/result and unchanged partial atomic-field map are retained. The initial source invariant and final source resource bounds are explicit; no machine state or future execution chooses the semantic result.

`ReadSourceResources` derives the initial invariant from existing EvalMemory and the actual builtin/dynamic name representation. Final source pointer widths follow from the existing heap-limit/scratch layout and resource contract. `ReadHeapMemory.afterReadHeap` combines these facts with the constructed reader's exact heap and memory growth to derive final AssocMemory, including every physical field capacity.

`evaluator_read_heap_correct` constructs complete native31, all scanner/object/list children and caller return, now with full evaluator state, final allocated-cell representation, encoded result and SOURCE atomic-map equality, in addition to exact heap/names/pages/growth and ordered I/O. No future representation or child run is assumed.

The PHYSICAL atomic halfword memory frame remains open. Source atomic-map equality does not establish it; full EvalMemory, Apply READ23/source metadata linkage, initialization and the complete interpreter theorem remain *not established*.

Root integration: 2379 jobs/1047 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes and runtime tests are unchanged.

## Shared arbitrary-I/O prefix and Evlis cons

`EvaluationInputs.tracePrefix` restricts a parent source trace budget. `EvaluationInputs.afterPrefix` uses source keyboard-prefix effects, actual ordered I/O and the full post-state from a uniform child hypothesis to derive every later child input: remaining input, queue/fuel/scratch, heap/atom ceilings and normal host capacity. It assumes no particular later child execution.

`EvaluationEvlis.evaluation_evlis_cons` uses the same full uniform contract for both children. It constructs actual native17/tick/hit6, head22, recursive17 using the original SAVED tail, alloc12 and original caller return, preserving exact source result/state/counters, memory/names/pages/growth and ordered I/O. The source allocation ceiling and both uniform child hypotheses remain explicit; the full source-capacity certificate and mutual recursors must discharge them. Both Evcon cases, conditional/application, remaining primitive lifting, collector/metadata coherence and module initialization remain open. Full interpreter correctness is *not established*.

Root integration: 2423 jobs/1121 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes and runtime tests are unchanged.

## Shared current Evcon selected and skipped branches

`EvaluationEvcon.evaluation_evcon_predicate` constructs the current guardless native18 entry/tick, predicate Eval22 and CURRENT post-predicate clause/tail refetch. Its uniform predicate hypothesis returns the same full evaluator state; source keyboard-prefix and actual ordered I/O derive every later-child resource. `EvaluationInputs.afterHit` derives the unchanged input contract across actual host-only bookkeeping.

`evaluation_evcon_selected` derives nonzero encoding from the source non-NIL predicate, reads CURRENT body fields, executes hit7/body22 and returns through the original native caller. `evaluation_evcon_skipped` executes NIL selection, hit8/CURRENT tail18 and both early-return labels to the original caller. Both retain exact source result/state/fuel/steps, full memory/names/pages/growth, encoding, ordered I/O and remaining input. Each still uses two SAME-contract uniform child hypotheses; the complete source mutual recursors must discharge them. Conditional/application, remaining primitive lifting, source-capacity/metadata/GC coherence, whole module initialization and final interpreter correctness remain open. Full interpreter correctness is *not established*.

Root integration: 2427 jobs/1125 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes and runtime tests are unchanged.

## Shared conditional and application collector entry

`EvaluationConditional.evaluation_conditional` constructs complete actual Eval22 entry/tick, cell address/index/static skip, native21/dynamic11 increment, QUOTE skip, COND18/hit3 and both original caller returns. Its one uniform Evcon hypothesis uses the SAME full evaluator contract and remains a mutual-induction duty. `EvaluationInputs.afterSilent` now retains the actual derived bookkeeping values of that full post-state; the source/resource/host contract is unchanged.

`ApplicationControl` constructs native20 without an entry tick, hit4, the SAVED pre-Evlis heap frontier, Evlis17 arguments, saved values/original function+environment for Apply19, and saved frontier/result for collect16. `evaluation_application_prefix` composes both uniform Evlis/Apply hypotheses to the REAL collect16 instruction under the original native20 caller. It derives every later child's resource/input contract from source and actual effects and retains exact counters, full state/memory/names/pages, encoding, growth and ordered I/O. It does not execute collect16. The collector's full common post-state/source-compatible identity, ordinary Eval22/native21 outer wrapper, mutual child discharge, source capacity/metadata coherence and initialization remain open. Full interpreter correctness is *not established*.

Root integration: 2433 jobs/1132 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes and runtime tests are unchanged.

## Ordinary Eval outer wrapper and exact collector ticks

`EvaluationOrdinary` executes BOTH actual QUOTE12/COND18 skipped comparisons for every encodable non-special original function, source field reads, native21/dynamic11 and application20 transfer. `evaluation_ordinary_wrapper` constructs complete native22/tick/cell/index/static skip and both original caller returns using ONE SAME-contract full application20 hypothesis. That hypothesis includes the collector and remains open; no particular future machine execution is assumed.

`CopyExactTicks.copy_correct_exact_ticks` constructs every actual native15 child/allocation and proves exact used = 1 + 3 × newly copied cells. It derives the global frame from actual ticks/allocations. `CollectExactTicks` composes the complete movement/compaction/count update/native16 invocation/return, retaining exact ticks and every global outside heap count1/fuel3/steps4. `collect_exact_source_cost` constructs a canonical car-first source collector and original source cost with the SAME actual result/frontier/heap/ticks and CollectedState. This does not equate arbitrary mixed-order source identities.

The later collector sections supply FULL common EvaluationState, EvalMemory, ordered names/pages, protected atomic domain and source I/O under explicit source tree resources. Complete application/GC integration with exact source-cost budgets, all uniform child discharge, source capacities/metadata coherence and initialization remain open. Full interpreter correctness is *not established*.

Root integration: 2439 jobs/1140 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes and runtime tests are unchanged.

## Actual collector bytes, names and evaluator globals

`CopyByteFrame` derives ensure/cell-store preservation below65536 and memory growth from current copy resources. `MoveByteFrame` constructs both actual word stores, every finite loop iteration and complete compaction with the same low-byte frame. `CopyExactTicks` and `CollectExactTicks` thread those properties and no-source-I/O effects through every actual copy child/allocation/move and native16 return.

`CollectorMemory.collect_exact_reader_memory` returns unchanged ordered builtin/dynamic names/frontier and atom capacity from actual low bytes/growth and the represented returned heap. `CollectedState.toAssocMemory` derives domain/physical width/address/capacity; child pointer encoding remains an explicit SOURCE invariant duty. `EvalMemory.afterCollector` restores atomic halfword loads using actual low bytes and source atomic-map equality, with allocated-cell representation kept as that separate duty.

`EvaluatorCopyProfile` records concrete instance/functions/templates/limits correspondence without execution fields. `EvaluatorState.afterCollector` derives every common reader/evaluator global from actual CollectedState/global frame; `ScanMemory.afterCollector` derives pages/type/maximum for the same declared capacity. The next section derives initial CopyRuntimeState from common inputs, relocated-child SOURCE encoding and FULL returned EvaluationState. Initialized profiles, exact-budget application/GC compatibility and complete mutual/initialization proof remain open. Full interpreter correctness is *not established*.

Root integration: 2447 jobs/1151 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes and runtime tests are unchanged.

## Collector source pointers and full evaluator state

`CollectorPointers` proves source child/root bounds for both original logical GC orders, nonincreasing renumbering and encoded fields across the original compactHeap's old and relocated regions. These are source invariants, not a claim that different orders preserve the same allocation identity. `collected_source_memory` combines original collection and an explicit source scratch-capacity certificate with the actual returned CollectedState to derive allocated memory and encoded root.

`CollectorInitial` derives freshness from current represented domain, source child validity from original HeapOrdered plus current represented fields, and root validity from represented/encoded inputs. `EvaluationInputs.collectorInitial` derives every copier entry resource from the common evaluator inputs and concrete runtime profile/same page maximum/saved mark. `EvaluationState.afterCollectorCopy` restores full common state from source pointer bounds and the actual returned collector/global/byte/growth frames. No full successor memory or state is assumed.

`collect_evaluation_state` constructs complete actual native16 and original caller return from that common contract, with full EvaluationState, ordered names/protected atoms/pages/globals, encoded root, exact ticks, ordered no-source-I/O and remaining input. It returns one car-first original source result and cost. Source copied-tree capacity and conservative `3*cells+1` fuel remain explicit. The next section replaces conservative fuel and completes application/ordinary composition for a given original car-first source collection with TWO original child IHs. Every-node capacity/ordering/live-pointer certificates, mixed-GC identity compatibility, global mutual induction, concrete initialized profiles/names/atomic memory, whole-module validation/instantiation and final interpreter theorem remain open. Full correctness is *not established*.

Root integration: 2451 jobs/1165 owned theorem audits; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes are unchanged.

## Exact source-cost collector and complete application composition

`CopySourceBudget.copy_correct_source_budget` constructs every actual copier child and allocation from a successful SOURCE copy and its EXACT `1+3*(sourceResult.next-next)` fuel, including early old-pointer stops. The source children's deterministic results derive all child budgets. Global/byte/growth/exact-tick/no-source-I/O frames are retained. Copied-tree SOURCE memory capacity remains explicit; conservative tree-size FUEL and child machine-run premises are absent. `CollectSourceBudget` composes the complete actual movement/count/native16 invocation/original caller with the same exact source cost.

`CollectorSimulation.collect_source_simulation` matches a GIVEN original car-first collection and original source cost under the SAME EvaluationInputs. It returns full EvaluationState, exact root/fuel/steps, ordered names/protected atoms/pages/globals, memory growth, no-source-I/O and remaining input. Current represented memory and original HeapOrdered derive source child validity; deterministic source copy matches the specified canonical identity.

`evaluation_application_collected` executes application20 with the SAVED pre-Evlis mark, both child calls, proved collect16 and original caller. It retains TWO same-contract Evlis/Apply IHs; the collector is no longer an extra IH. `evaluation_ordinary_collected` composes complete Eval22/native21 and both original caller returns with that proved application. Canonical source GC and source represented-tree capacity/ordering/live-mark/final-ceiling certificates are explicit. Arbitrary original mixed-GC identity compatibility, every-node certificates, the FOUR mutual source recursors, initialized profiles/names/atomic metadata, whole binary validation/instantiation and the final interpreter theorem remain open. Full correctness is *not established*.

Root integration: 2459 jobs/1172 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes are unchanged.

## Primitive branches under the common evaluator contract

`EvaluationPrimitives` discharges ATOM, EQ, CAR, CDR and CONS into the same full EvaluationSimulation contract. `evaluation_silent_primitive` consumes all five original non-I/O ApplyCost constructors directly, retaining noncanonical dispatch intervals, actual field calls/allocation/original caller, exact ticks, encoded results, full memory/ordered names/pages/protected atoms and no-source-I/O/remaining input. No primitive/callee/recursive IH remains for these branches; CONS has an explicit source final-allocation ceiling.

`ReadPendingAny` proves the real native31 cache-mask/pending8 assignment for any old 32-bit pending and full common-state preservation. `EvaluationReadValue` derives every reader-body input from current common inputs plus source records/final-capacity certificates, constructs the prefix once and all scanner/object/list children, and returns full common state. `EvaluationApplyRead` composes complete actual Apply19 READ23/tick/dispatch/fields/hit16/native31/reset/body/return labels for arbitrary I32 pending, with full memory/names/pages/protected atoms, exact source cost, encoded result, ordered I/O and remaining input. No callee run is assumed.

`EvaluationApplyPrint` derives NUL-terminated spelling representation from current builtin/dynamic records and PrintMemory from current common state plus pure source spelling/record correspondence. It composes complete actual Apply19 PRINT28 with full state/encoded result/exact counters/ordered I/O/remaining input. Concrete reader/printer bindings, original16-bit PRINT heap window, source record/spelling and heap/atom capacity coherence at every evaluator node are explicit remaining duties. Full mutual source induction, mixed-GC identity compatibility, module initialization/binary validation and final interpreter theorem remain open. Full correctness is *not established*.

Root integration: 2469 jobs/1190 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes are unchanged.

## Source names retained by actual READ and PRINT

`SourceNames` separates source records/frontier from EvalState, which does not contain them. First-offset spelling preserves every previously visible name when records append, even with duplicate offsets. `ReadNameExtension` proves append/frontier preservation through every original scanner, object/list reader, intern and allocation branch, then lifts the result to the original finite Read/ReadObject/ReadList relations. Existing spellings survive every such READ.

`NamedEvaluationState` retains current source metadata alongside the full common represented state and derives PrintMemory without an extra per-call spelling/record certificate. Actual tick and pending reset preserve the metadata. `NamedEvaluationResult` erases to the existing common result. `evaluation_read_value_named` constructs the actual native31 reset/body/caller with the exact returned source records/frontier; `evaluation_apply_read_named` composes the complete Apply19 READ23 and both native return labels. `evaluation_apply_print_named` constructs complete Apply19 PRINT28 retaining the same metadata. All results keep full memory/names/pages/protected atoms, exact counters, encoded result, ordered I/O and remaining input. Source final capacities, concrete bindings and the original PRINT heap window remain explicit.

These local results do not establish all-node metadata induction, completeness of annotations for the original existential primitive interfaces, original31/runtime12 initialized name compatibility, mixed-GC identity refinement or whole binary validation/instantiation. The complete interpreter proof is *not established*.

Root integration: 2477 jobs/1211 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes are unchanged.

## Annotated source evaluation and all seven actual primitives

`NamedSourceCost` adds source name boundaries to all18 original Eval/Evlis/Evcon/Apply constructors, sharing child boundaries in execution order. It retains saved Evlis tails, current-state refetch, Pairlis changes, both original GC choices, exact costs/results/events and interval dispatch. Named READ keeps the original boundary witness and exact reader metadata; named PRINT uses current spelling and retains metadata. `NamedSourceProperties` proves cost erasure and name extension through all four mutual source recursors, then derives original-spec erasure, spelling persistence and original ordered I/O/input traces.

`NamedPrimitiveSource` consumes those concrete READ/PRINT witnesses to construct complete actual Apply19 executions with fixed source metadata and exact original dispatch tags. `NamedUniformPrimitives` constructs ATOM/EQ/CAR/CDR/CONS retaining their source boundary, and `named_uniform_primitive` discharges all seven source primitive branches under the same full named uniform machine contract. No primitive/callee/recursive IH is assumed for these branches. Source final capacities, the original PRINT heap window and concrete bindings remain explicit; resolve is a recursive child duty.

Erasure is not annotation completeness. Coherent annotations for arbitrary original existential interfaces, actual original31/runtime12 initialization, every-node capacity/ordering/live-mark certificates, full actual mutual simulation, mixed-GC identity refinement and whole binary validation/instantiation remain open. The complete interpreter proof is *not established*.

Root integration: 2485 jobs/1245 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes are unchanged.

## Recursive machine branches retain source metadata

`NamedEvaluationBase` constructs native NIL calls, Eval22/Evlis17 NIL, finite symbol lookup and full QUOTE with unchanged source boundaries and no child IH. `NamedEvaluationResolve` and `NamedEvaluationAnonymous` construct lookup or full Pairlis/current body refetch before one uniform named child hypothesis. `NamedEvaluationEvlis` composes actual head22, saved old tail17, alloc12 and caller with two named IHs, passing before→middle→after metadata through the children and retaining it after allocation.

`NamedEvaluationEvcon` constructs guardless entry, predicate22 and current-state clause/tail refetch, returning full named middle state and later inputs. Both selected body22 and skipped current-tail18 branches construct their actual hits and original return labels with two named IHs. `NamedEvaluationConditional` composes native22/cell/native21/dynamic-counter/COND18 and both caller returns with one named Evcon IH.

`NamedEvaluationApplicationPrefix` executes native20 with both named Evlis/Apply children and saves the pre-Evlis GC mark, deriving actual collector inputs and retaining the fixed returned metadata. `NamedEvaluationApplicationCollected` composes the proved source-cost collector16 and original native return, retaining the same records/dynamic names and full common state/counters/encoding/ordered I/O/input; no third collector IH is assumed. `NamedEvaluationOrdinary` and `ordinary_collected` construct Eval22/native21/application20 and both caller returns, retaining only the two original named child IHs.

All18 actual branch shapes now share the named full contract in the stated certified scope. The four complete actual mutual simulations remain open: child IHs and every-node source capacity/ordering/live-mark/represented-copy/car-first certificates still need discharge. Original mixed-GC identity compatibility, source annotation completeness/conservative original-interface compatibility, initialized original31/runtime12 records and whole binary validation/instantiation also remain open. Full interpreter correctness is *not established*.

Root integration: 2505 jobs/1261 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes are unchanged.

## Complete mutual construction under explicit source certificates

`SourceNodeResources` states source final heap and atom capacities. `SourceGcCompatibility` separately states source car-first identity compatibility, source heap ordering, saved-mark order and represented copying capacity. `CertifiedSourceCost` retains all18 original annotated source constructors with these explicit source conditions, necessary pointer/binding certificates and the original PRINT window. Original mixed HeapCollectCost remains a separate premise. None of these certificates contains an actual machine state, execution, callee correctness or IH. Their existence for the intended original scope remains open.

`CertifiedSourceProperties` erases each certified relation to the exact annotated source relation, exposes its source capacities and proves the original specification. `CertifiedMutualSimulation` then uses all four source recursors to discharge every recursive machine IH: it constructs all18 actual branches, all child and original caller executions, and the proved GC/READ/PRINT paths. Every result retains the same fixed source names, full represented state, encoded result, exact counters, growth, ordered I/O and remaining input. Concrete instance/profile/closure bindings remain explicit.

`CertifiedCorrectness.certified_eval_correctness` states original Eval AND the full actual native22 caller result; corresponding Evlis/Evcon/Apply theorems are included. These are readable conditional intermediate theorems. Source certificate existence/propagation, original existential metadata annotation completeness, intended mixed-GC refinement, initialized original31/runtime12 records/atomic map and whole4604-byte decoding/validation/instantiation remain open. The complete interpreter proof is *not established*.

Root integration: 2513 jobs/1281 owned theorem audits, standard axioms only; [receipt](../docs/verification-archive.md#historical-records). Runtime bytes are unchanged.

## Complete candidate module typing and instantiation

`ModuleImage` records the complete explicit AST produced by the owned decoder probe. `ByteProvenance.current_bytes` proves its flat input equals the preserved72-block4604-byte image. An exact native decoder-to-AST comparison returns true; this is test evidence. The formal whole-binary decoding equality is now proved by `WholeModule.shipped_decoded`.

`ModuleValidation` proves executable validation and the foundation's declarative module typing of the candidate AST. `ModuleShape` proves all section counts, i32 memory min1/max2048, globals/table declarations, no implicit start/elements, and three data payloads of478/48/0 bytes at0/32768/65536. `ModuleImports` proves the actual five ordered import signatures have canonical typed host closures and all constant global/data offset expressions evaluate. `ModuleAllocation.module_instantiates` proves there exists a foundation Instantiate of that same complete candidate AST, including concrete allocation, bounds and data memory initialization. These proofs assume no future execution; host behavior remains the existing explicit browser model.

The direct whole-decoding kernel attempt exceeded roughly57GiB RSS and was intentionally stopped; the compositional section/body proof below now closes whole decoding. Browser setup separately invokes run36 to initialize scratch. That warm-up and concrete initial runtime profiles/name records/atomic map are now supplied below. Every-node source metadata, original-scope source certificate/annotation completeness, mixed-GC refinement and the final initialized whole interpreter theorem remain open. Complete interpreter correctness is *not established*.

Root integration: 2,533 jobs / 1,302 owned theorem axiom audits, standard axioms only, no sorryAx.

## Segmented binary decoding

`ParserComposition` proves complete-parser mapping and ten actual section reader composition laws, retaining errors and trailing-byte checks. `ParserWindows` retains exact underlying bytes and absolute cursors; content-only slice comparison cannot supply those equalities. `CodePayload` is definitionally the same inner codeBody reader and composes raw code successes and existing complete certificates. `ModuleFields` provides small exact field views to avoid reducing the unrelated full AST.

`SectionPayloads` proves all eight complete noncode payload decodings and exact current-byte provenance. `RunBody` adds the previously uncovered native36 wrapper: it sets scratch to65536+8×max(heap_limit,initial_count), then invokes Eval22(0,0). The legacy33-window receipt remains unchanged (31 functions plus2 declarations); the separately proved wrapper reaches all32 functions. `CodeFields` identifies all candidate bodies/locals and type-index pairing with the independently verified named code, by definitional equality.

Whole code-vector/section-fold decoding and exact global-window composition are now proved below. Concrete runtime profile initialization/warm-up are now supplied below; original source certificate/metadata/mixed-GC refinement and the final whole interpreter theorem remain open. Complete interpreter correctness is *not established*.

Root integration: 2,549 jobs / 1,386 owned theorem axiom audits; 84 new audits, standard axioms only, no sorryAx.

## Whole shipped-binary decoding, validation and instantiation

`ScalarDecoder` supplies exact actual const/numeric parser equations. `ModuleCursor` and `CodeCursor` preserve the original backing ByteArray and absolute clamped byte/take cursors. `RawCodeWindows` proves all32 raw code successes and their exact next cursors in that full buffer; `CodeVector.decoded` composes them into the actual complete code vector. `GlobalSections` proves all8 complete noncode payloads at their actual global windows. `CustomSection` retains the debug suffix permitted by the custom name reader.

`FoldReader.fold_reader` is definitionally the foundation's `foldSections`, including header, section order, framing and errors. `SectionFold` supplies all9 actual callbacks. `WholeModule.reader_decoded` consumes every byte; `WholeModule.folded` transfers that result to the foundation fold; exact type/code counts and pairing yield `WholeModule.shipped_decoded`:

```lean
Decoder.decode EvconRepairBinary.bytes = .ok ModuleImage.module
```

`DecodedModule.instantiates` joins that exact shipped decoding to executable validation, declarative module typing and foundation instantiation of the SAME module, using canonical modeled imports, evaluated initializers, bounds and initial data writes. It assumes no successful whole decoding or future interpreter execution.

The separate JavaScript-triggered native36 scratch warm-up and concrete initial runtime profiles/name records/atomic map are now proved below. Original-scope source certificate/metadata annotation completeness, mixed-GC refinement and the final finite initialized interpreter theorem remain open. Complete interpreter correctness is *not established*.

Root integration: 2,571 jobs / 1,495 owned theorem axiom audits; 109 new audits, standard axioms only, no sorryAx. Runtime bytes and the original104 source pins are unchanged. [Receipt](../docs/verification-archive.md#historical-records).

## Actual allocation and initialized READ/Eval state

`InitializationFrames` proves every actual successful data write preserves native closures, tables, globals and memory lengths/types. `AllocatedProfile` derives identity function/global addresses, all32 native closures, one-page memory/full declared type, the empty table and exact evaluated global values/mutability from actual allocation.

`InitialRuntime.runtime` constructs concrete READ/Eval bindings and closures from that allocation. Builtin spelling data remains a length12 parameter; constructing this machine runtime does not prove its physical spelling representation or original source correspondence.

`InitializedStore.store` is the deterministic result of actual data initialization. Its fallback is proved unreachable, and this SAME store satisfies foundation Instantiate. `reader_state` derives the actual READ/Eval entry contract at count0/fuel1000000/frontier478/steps0/cache0/pending0/scratch0. `eval_nil` constructs complete actual Eval22 NIL execution and caller return from that store, with one tick/hit0. It assumes no future successful execution and is not the separate native36/browser warm-up.

Actual builtin spellings/pointer table, concrete initial source atomic representation, higher runtime profiles and separate browser configuration/warm-up/restoration are now supplied below. Every-node original31/runtime12 metadata, original-scope source certificates/mixed-GC refinement and final finite initialized interpreter correctness remain open. Complete interpreter correctness is *not established*.

Root integration: 2,579 jobs / 1,522 owned declaration axiom audits; 26 new theorem audits and one runtime-constructor audit, standard axioms only, no sorryAx. Original104 source pins and shipped bytes are unchanged. [Receipt](../docs/verification-archive.md#historical-records).

## Actual initialized memory and builtin names

`InitialData` constructs the actual sparse one-page memory, applies the 478-byte names segment at zero and the 48-byte pointer table at 32768, and proves the empty segment at 65536 is inert. `store_memory` identifies this memory with the existing deterministic `InitializedStore.store`; `byte_view` proves every initialized byte without evaluating a full zero-page list.

`InitialBuiltins` derives all twelve names/NULs and all four-byte little-endian pointer entries, then supplies `ReadMemory` and the actual READ entry state from that same store. The original 471-byte prefix and all thirty-one original spellings are preserved. Initial first-match lookup on ASCII tokens agrees with the original records plus appended LAMBDA; the browser host restricts source and READ input to ASCII. This lookup result is separate from every-node source metadata and atomic-field representation.

The initial source atomic map, native36/browser warm-up and concrete higher runtime profiles are now supplied below. Every-node metadata/certificates, shared execution invariants, mixed-GC refinement and the final finite initialized interpreter theorem remain open. Complete interpreter correctness is **not established**.

Verification uses the existing pinned Iris-Wasm model and Lean 4.36.0 on remote host. Interactive edits use one private Lean language server; the final root is compiled separately. [Source-bound build and axiom receipt](../docs/verification-archive.md#historical-records). Work aided by Muse Spark and Codex.

## Original initial atomic fields

`InitialSource.bytes` uses the original 471-byte runtime prefix and appended LAMBDA independently of Wasm memory. It equals the actual initialized data. Every protected halfword load agrees with this source image.

At an empty original heap, representable pointer fields are atoms. `atomic_fields_iff` characterizes all offsets below frontier478 whose two source halfwords have such representations; `atomic_fields_complete` proves every protected physical read with original empty-heap pointer bounds belongs to this domain. The definition does not select only builtin examples. `builtin_domain` additionally certifies all twelve builtin offsets.

`eval_memory` derives the empty source heap and all defined atomic field loads, while `reader_atomic_below` establishes the existing READ byte-frame precondition. `initial_representation` combines these with actual initialized READ state and memory. It does not equate the original32-record reader list with the runtime12-record table or supply every-node metadata/certificates. Native36 warm-up and higher runtime profiles are now supplied below; every-node shared invariants, mixed-GC refinement and full interpreter correctness remain open.

[Source-bound root build and ten theorem audits](../docs/verification-archive.md#historical-records). Work aided by Muse Spark and Codex.

## Full evaluator, printer and copier profiles

`InitialProfiles.evaluator` derives all evaluator helper closures from the same allocated module, including repaired Evcon18. `printer` supplies mutually recursive object34/list35 and their field/decoder/output helpers. `copier` supplies copy15/alloc12/tick6 and the declared 2048-page capacity, with its finite address/page bounds proved.

`printer_bindings` and `copyProfile` establish all shared templates/closures/indices required by existing simulations. `collector_binding` supplies the actual collect16 body and six locals. `evaluator_state` reads the immutable initial0 and dynamic11 globals from the actual initialized store; `printer_state` follows from the common state. `initial_representation` combines full machine state with original source EvalMemory and its protected atomic domain.

These concrete runtime inputs are discharged. Native36/browser configuration/warm-up/restoration are now supplied below. Every-node source/name/memory invariants, source certificate existence, mixed-GC refinement and the final initialized interpreter theorem remain open. Full interpreter correctness is **not established**.

[Combined source-bound root build and axiom audits](../docs/verification-archive.md#historical-records). Work aided by Muse Spark and Codex.

## Actual constructor warm-up

`WarmupCore.run_call` proves the complete shipped native36 body: choose max(heap_limit, immutable initial_count0), write scratch9 to 65536+8×heap_limit, execute Eval22(0,0) with fuel1 and return to the original caller. Both limit branches are proved. The exact one-tick result is fuel0/steps1/hit0, without a memory access to scratch.

`BrowserWarmup.Options` covers every integer accepted by interpreter.js, including zero settings. `export_names` ties actual allocated export names to the shipped indices. Configuration and the saved-fuel/fuel1 assignment derive the actual READ entry state; `native_run` supplies operational execution. `restored_final`, `restore_world`, `restored_state` and `restored_memory` show that fuel and steps are restored, constructor rules are cleared, the full evaluator state holds and the original initialized memory is preserved. Host assignments match the pinned JavaScript source; this is not a general JavaScript/browser semantics proof.

Every-node source metadata/shared invariants, original-scope source certificates, subsequent READ memory growth/resource bounds, mixed-GC refinement and the final initialized whole interpreter theorem remain open. Complete interpreter correctness is **not established**.

[Source-bound root build and seventeen theorem audits](../docs/verification-archive.md#historical-records). Work aided by Muse Spark and Codex.

## Original READ name-table projection

`ReadAsciiProjection.project` filters only non-ASCII name records and retains the original EvalState, frontier and pending byte. `initial_reader` and `initial_extension` identify the original31-record table plus LAMBDA and every appended ASCII dynamic record with the actual twelve-record search table plus those same dynamic records.

The mutual `read_cost`, `object_cost` and `list_cost` proofs cover every finite original branch, including both intern cases and recursive proper lists. Result pointers, source state except records, exact ticks and ordered I/O are unchanged. Scanner normalization proves ASCII token/lookahead/remaining-input preservation. The `read`, `object` and `list` theorems derive costs from the original specification, so no cost certificate is an input. `body_execution` connects the original source via this proved projection to the actual scanner/object body using the existing physical representation/resource contract.

The invariant explicitly requires ASCII pending and remaining keys (and an ASCII supplied object token). The initial pending byte is zero. This does not establish raw-cache pending ASCII after every evaluator/READ entry: that coherence, projected physical representation, PRINT metadata, source certificate existence, later READ growth and mixed-GC refinement remain open. Complete interpreter correctness is **not established**.

[Source-bound root build and twenty theorem audits](../docs/verification-archive.md#historical-records). Work aided by Muse Spark and Codex.

## Recursive name fuel failure

The complete native33 fuel-exhaustion proof constructs all recursive calls and exact earlier prefix observations for every finite stored non-NUL name. The initialized entry derives memory and runtime bindings for each of the twelve actual builtin spellings. Fuel≤name length and host capacities/no mutations are explicit. [Checked entries and assumptions](../audit.md#wasm-recursive-name-failure-execution). Remaining object/list/READ/Eval/Apply/GC failures and the full interpreter theorem stay open.

## Original READ uniqueness

[OriginalReadDeterminism](SectorLispWasm/OriginalReadDeterminism.lean) proves that any two finite original
READ derivations from the same complete reader state and context return the
same complete state, typed pointer and ordered BIOS events. The costed theorem
also proves identical tick costs by mutual induction over the original
reader/object/list rules. The uncosted theorem derives both cost witnesses
internally; it requires no machine run, canonical fields, ASCII restriction or
source metadata normalization. This is a source correspondence dependency,
not a full interpreter simulation or a completion of the remaining requirements.
Work aided by Muse Spark and Codex.

## Fixed original READ field diagnostic

[OriginalFrozenReadEvalGap](SectorLispWasm/OriginalFrozenReadEvalGap.lean) proves that **every** original READ
of `(CAR (QUOTE A)) ` from the fixed `InitialSource.reader` is followed by
**no successful original Eval**, for any primitive effects, environment,
returned state, result or event list. Kernel evaluation constructs the genuine
original four-cell READ graph (root cell3, frontier4, name frontier480,
31 ticks); original READ uniqueness identifies every other witness. Original
QUOTE/NIL/Evlis/argument allocation then force CAR to fetch the newly interned
atom478, which lies outside the fixed initial partial field domain. No GC is
reached, so neither mixed traversal order can supply a successful derivation.

An [independently recorded execution](../docs/wasm-original-read-field-gap-receipt.json) of the existing shipped 4603-byte WASM
returns raw word65 for the same initialized input: 31 READ ticks and seven
Eval ticks, without seeded memory or mutations. This runtime observation is
not a kernel `BrowserRun` theorem. The result exposes a discrepancy for this
fixed frozen-field initializer; it does not settle other metadata choices,
refreshed `ReadFields`, every refinement direction or the whole interpreter.
The original scope and remaining unchecked requirements are retained.
Work aided by Muse Spark and Codex.

## Signed event mutation boundary

The [signed count bridge](../docs/wasm-signed-host-count.md) proves complete outcome equality for
arbitrary ordered mutations and event replies/faults, then constructs successful
and failed typed event import calls. Concrete exported count ≤ accepted heap
limit ≤ 1000000 remains explicit; deriving it through the whole interpreter is
still open. No source scope or unchecked requirement is changed.

## Returned allocation and collector count bounds

[The two concrete count-bound bridges](../docs/wasm-signed-host-count.md#count-bounds-from-allocation-and-collection) derive the current count
bound internally from the actual allocator return update/limit guard and the
collector's returned reduced-frontier state. Complete signed event outcomes
match for arbitrary ordered mutations, including faults and earlier writes.
Accepted heap limit and host count binding remain explicit; full recursive
count-bound propagation and the original whole-interpreter scope remain open.

## Complete shipped count-writer classification

[The kernel-certified module scan](../docs/wasm-signed-host-count.md#complete-image-count-writer-classification) proves that only alloc12 and
collect16 write the count global in any native body of the complete decoded
shipped image, traversing all nested branches/blocks/loops. Dynamic prefix,
saved-mark/frontier and call-frame invariants still require proof; this static
certificate does not close the full host or interpreter requirements.

## Signed host frames and initialization anchor

[The global-frame and constructor results](../docs/wasm-signed-host-count.md#signed-host-global-frames-and-actual-initialization)
preserve the complete globals for every signed mutation/event normal or fault
outcome, without count/capacity bounds. The actual restored constructor supplies
zero count for every accepted option, including heap limit zero. Arbitrary
recursive count propagation, saved marks and remaining original-scope duties
still require proof; no unchecked requirement is closed.

## Complete browser outcome global frames

[The all-import frame theorem](../docs/wasm-signed-host-count.md#all-browser-import-outcome-global-frames)
preserves the entire global list for every computed browser outcome, including
all five typed imports, mutation faults, output/event-limit errors and abort.
It needs no count/capacity bound and retains earlier memory writes. This is a
model frame theorem; the full dynamic count/call-frame induction remains open.

## Actual Core/host global-write paths

[The dynamic global-frame certificate](../docs/wasm-signed-host-count.md#actual-machine-global-write-paths)
connects all import outcomes to actual normal steps and terminal failures. Every
Core step either preserves globals or replaces one existing global, including
nested label/local contexts. Every actual finite browser prefix and host-failed
execution has the corresponding in-bounds global-write path. Reachable writer
provenance and count/saved-mark bounds still require proof; no unchecked duty
is closed and the original metadata/mixed-GC scope is retained.

## Actual prefix closure frames and allocated native provenance

[Closure and native-table certificates](../docs/wasm-signed-host-count.md#closure-frames-through-every-real-execution-prefix)
retain the entire function list through all real Core/host prefixes and full
host-failed executions. The entire actual allocated table has count writers
exactly12/16 and native closures at the initialized instance; both facts hold at
every actual restored-constructor prefix. Concrete writing-closure lookups are
therefore at12/16 with exact instance maps. Active code/context provenance and
numerical count/saved-mark invariants remain open; original scope and unchecked
duties are retained.

## Native caller graph and actual indirect-call trap

[The complete call and table certificates](../docs/wasm-signed-host-count.md#complete-native-direct-call-graph-and-indirect-call-site)
identify application20 as the only direct collect16 caller, allocator callers
14/15/17/19/30 and Eval22 as the only indirect-call site. All actual prefixes
preserve the initialized empty tables, so any indirect call takes the actual
Core missing-address trap step. Active code/frame origin and count/saved-mark
bounds still require proof, including both memory.grow branches. Original scope
and all unchecked requirements are retained.

## Current and nested frame instances

[The real frame-instance invariant](../docs/wasm-signed-host-count.md#exact-instances-through-nested-execution-frames)
preserves the initialized instance in the current frame and all administrative
local frames through every real Core/host prefix, including native invocation,
label/local contexts, exact saved host resumption and both memory.grow branches.
The actual restored-constructor call supplies the initial frames. Active native
instruction ownership and numerical saved-mark/count bounds remain open.
