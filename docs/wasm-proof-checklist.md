# Remaining WASM proof duties and evidence

The original roadmap had5 open parent duties and11 open child duties:16 boxes
with parent/child overlap. It now retains those original requirements and adds34
actionable open leaf gates. All50 open tree boxes include ancestors and must not
be counted as independent remaining work. The34 leaves span the same5 duties:
original all18 correspondence; complete failure triggers; accumulated host
failures; original raw-field/mixed-GC behavior; and the final successful theorem.
No original requirement was closed by this documentation change. Gate sizes vary;
these counts provide neither a completion percentage nor a time estimate.

The detailed gates are in [the original roadmap](../progtree/interpreter-wasm.md).
Each parent remains open until its entire original scope and all dependencies
are supported by actual source, execution, Lean and delivery evidence.

## Current verified prerequisites

- [x] Current and all nested local frame instances remain initialized through every actual Core/host finite prefix: `CallFrameInstances.initialized_run_frames`.
- [x] The entire function table remains fixed; native direct count writers are12/16, collect16's only direct caller is20: `StoreFunctionFrames`, `ReachableNativeWriters`, `NativeCallerGraph`. Available-body facts do not identify active opcode origin.
- [x] Every prefix preserves empty tables and supplies the actual indirect-call missing-address trap: `StoreTableFrames.prefix_indirect_trap`.
- [x] Every physical countslot1 change at an actual initialized-call prefix is a logical global1 update in the common instance: `ResolvedGlobalIndices.initialized_count_update`.
- [x] Every actual initialized-call prefix keeps its enclosing scope free of direct count writes, including exact host resumption and both memory.grow alternatives: `NativeScopeWrites.initialized_run_free`.
- [x] Any count-changing step after such a prefix crosses an actual child local-frame reduction with exact label contexts: `NativeScopeWrites.initialized_changed_local`. This witness does not yet identify that frame's native address.

- [x] Every surviving local frame at every initialized-call prefix has a concrete native invocation entry and real frame/code projection history: `NativeFrameOrigins.initialized_run_origins`. Full parent-prefix/store/world correlation remains open.
- [x] Every actual count change has an exact innermost logical1 write scope with concrete native-entry address12/16: `NativeFrameOrigins.initialized_count_writer`. Numeric count/saved-mark bounds remain open.

[The native-origin proof and its precise history scope](wasm-native-frame-origins.md)
separate these new execution results from the remaining correlated-history/PC
and numerical gates.

The latest two proof commits,0968e758 and a842d011 on
`proof/wasm-interpreter`, added3 mapping and9 scope theorems. Each module, the
current root and the combined12-theorem audit passed strict Lean4.36.0 checks
with standard axioms and no warnings/errors/sorry. These are prerequisites;
the original full proof is still incomplete.

## Immediate dependency order

1. Extract correlated actual native-entry, address and frame/code evolution histories for every active child local frame, preserving host holes and label/local return/trap contexts.
2. Use those histories with the direct count-writer table to derive actual writer owner/PC12 or16. A closure table certificate alone is insufficient.
3. Derive application20 local3's saved pre-Evlis count, its order relative to active marks and its bounds across Evlis/Apply/GC.
4. Prove allocator bounds for every real prefix, including guards, ensure, writes and failures.
5. Prove copy/collector mark/base/next/scratch bounds for every real prefix and return/failure branch.
6. Combine these results with actual initialization and all host global frames to derive count≤accepted limit≤1m and discharge every signed host mutation boundary.

Both memory.grow alternatives remain required. Qualified `reduce_det` is not
unconditional successor equality and cannot justify checking only a chosen
successful execution.

## Original scope and known gaps

The frozen READ/ReadFields distinction, original older metadata, raw PRINT
aliases, all allowed mixed-GC outcomes and all18 source cases remain in scope.
The fixed `InitialSource.reader` `(CAR (QUOTE A))` original READ/no-successful-Eval
result is kernel-proved; the existing WASM return65 observation is not a kernel
BrowserRun. The earlier raw PRINT certificate completeness gap is also preserved.
These results do not establish that every refinement direction is impossible.
The existing source/direction clarification remains pending; it is neither
repeated nor inferred from elapsed time.

Finite carried-source certificates and `RepairedRecordSourceProgram` are not
the full original theorem. Source support, Lean verification, public delivery
and upstream acceptance are separate gates. Existing completed and UNKNOWN
external jobs remain preserved without replay. Personal GitHub CI remains
disabled; the proof and required verification stay on OD.
