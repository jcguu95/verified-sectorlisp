# Remaining WASM proof duties and evidence

The original roadmap had5 open parent duties and11 open child duties:16 boxes
with parent/child overlap. The expansion retains all34 leaf requirements. H06 is
now verified by its actual source/Lean acceptance record:33 leaves remain open,
49 open tree boxes include ancestors, and55 boxes are checked (the original54
plus H06). All5 parent duties and11 child duties remain open. The leaves span the
same original source/failure/host/raw-field/final-success scope. Counts provide
neither a completion percentage nor a time estimate.

The detailed gates are in [the original roadmap](../progtree/interpreter-wasm.md).
The [expanded acceptance register](wasm-expanded-gates.md) assigns stable IDs
to all34 leaves and records their dependencies and concrete acceptance artifacts.
H06 is verified; the remaining33 leaves and prerequisite theorems are tracked separately.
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

The subsequent `NativeFrameOrigins` module added13 public theorems.
`ActiveStackShape` adds10 and `StatefulFrameOrigins` adds6. The latter formal
modules, current root and combined41-declaration dependency audit pass strict
Lean4.36.0 checks with standard axioms and no warnings/errors/sorry.

- [x] Every actual initialized-call prefix has only an active administrative label/local chain; passive suffixes and label continuations are basic-only: `ActiveStackShape.initialized_run_shape`.
- [x] Every surviving local frame has a real stateful scope BrowserRun ending at the exact current store/world and an entry store/world reachable from the parent root: `StatefulFrameOrigins.initialized_run_origins`. Exact chronological parent subprefix, historical instruction slice and PC are still open.

[Stateful history scope and its remaining parent-history obligations](wasm-stateful-frame-origins.md)
record the distinction from the earlier projected traces. No original leaf gate
is closed solely by these prerequisites.

- [x] The exact innermost direct count-write leaf and its concrete entry12/16 now share the same stateful origin, actual entry store/world and scope BrowserRun; complete source/result contexts are retained by `OwnedStatefulCountWrite`: `StatefulCountWrite.initialized_stateful_count_writer` and `initialized_owned_count_write`.

[The stateful count-write association](wasm-stateful-count-write.md) adds8 public
declarations; its module/current root/combined49-declaration dependency audit
pass strict Lean4.36.0. Exact historical parent subprefix, invocation slice/PC and
numerical bounds remain open.

- [x] Every surviving local frame in every specified real initialized-call configuration journal has a native entry located at a historical Core invocation slice in that same journal, a real chronological parent prefix/suffix and a stateful scope BrowserRun: `JournalFrameOrigins.initialized_journal_origins` and `origin_parent_split`.

[Actual parent configuration journals](wasm-journal-frame-origins.md) add12 public
declarations; formal module/current root/combined61-declaration audit pass strict
Lean4.36.0. The exact count-write witness still needs its journal-record/slice
association; caller/PC/mark and numerical gates remain open.

- [x] Every count change after every specified actual initialized journal has the SAME innermost direct leaf, concrete entry12/16, historical invocation slice, exact chronological parent prefix/suffix and stateful scope BrowserRun; complete Core contexts are retained: `JournalCountWrite.initialized_count_writer` and `initialized_owned_count_write`.

[The historical count-write association](wasm-journal-count-write.md) adds5 public
declarations; formal module/current root/combined66-declaration audit pass strict
Lean4.36.0. Actual collect16 caller20/call-site, marks and numerical gates remain
open. The earlier journal/count-write association dependencies are now met.

- [x] Every actual allocated function export differs from collect16; export selection supplies the initial-index restriction independently: `CollectCallerBridge.exports_not_collect` and `export_index_ne`.
- [x] Arbitrary seeded globals/memory with actual fixed funcs/tables and caller maps preserve direct call16/invoke16 absence in the enclosing non-collect initial-call scope: `CollectCallerBridge.initial_call_free`.
- [x] The SAME observed native entry in an actual parent journal has address20 when its current stateful scope is not direct call16/invoke16-free; all actual scope-prefix frame/table invariants are derived: `CollectCallerBridge.scope_caller`.

[The stateful collect caller bridge](wasm-collect-caller-bridge.md) adds12 public
declarations; both formal modules/current root/combined78 audit pass strict
Lean4.36.0. Actual collector-event/innermost-caller extraction, PC, saved marks and
numerical bounds remain open. The original34 leaf gates remain unchecked.

- [x] Every specified actual collector record in a seeded initial-call journal has an innermost native caller20, its prior observed entry/stateful history, a real chronological collector split and exact source/result CoreSlice: `CollectInvokeOwners.journal_observed_caller`.
- [x] The same innermost caller20 scope exposes the invoke16 arguments and created callee frame/body in an explicit CoreSlice of the same enclosing step: `CollectInvokeLeaf.owned_leaf_caller`.
- [x] Actual allocated export selection supplies initial index≠16 for that same observed collector slice, retaining arbitrary seeded globals/memory: `CollectInvokeOwners.exported_observed_owned`.

[Actual collector invocation origins](wasm-collect-invoke-origin.md) add12 public
declarations; both formal modules/current root/combined90 audit pass strict
Lean4.36.0. The actual collector-event/innermost-caller extraction is now met under
the stated seeded-root profile and actual initial/export restriction. Temporal
PC/local3 marks, generic seeded count-write coverage and numeric bounds remain
open; no original combined leaf gate is closed by this narrower prerequisite.

- [x] H06: every active native child has its fully correlated journal history, and every arbitrary-seed count change has the SAME actual direct opcode/native entry12/16 and historical parent/scope association: `SeededCountWrite.seeded_owned_count_write` and `seeded_count_writer`.

[H06 acceptance and arbitrary-seed count-write origins](wasm-seeded-count-write.md)
add3 declarations; strict module/current root/combined93 checks pass. This closes
one original leaf, with33 remaining. Temporal local3/mark/numeric and full-source
obligations remain open.

- [x] Actual native20 entry derives its exact instance, six-local frame, arity1 and body: `ApplicationMarkOrigins.entry_shape`.
- [x] Actual native20 entry and actual global1 lookup construct the hit4/read/save prefix with its exact store/world and saved slot: `ApplicationMarkSave.entry_prefix`.
- [x] Every specified real suffix from the actual post-save application configuration retains local3 through nested Evlis/Apply/GC: `NativeLocalSlots.application_tail_slot` and `ApplicationMarkSave.application_suffix`.

- [x] Every specified observed collect16 in the same actual initial-call journal has its prior caller20 entry, real setLocal3 parent step and saved local3, with chronological record sublist and exact scope prefix/suffix: `RecordedCollectSave.journal_observed_save`; the exported variant derives its index restriction from the actual descriptor.

[Application mark milestones](wasm-application-mark.md) now verify M1–M4. The
[recorded save proof](wasm-recorded-application-save.md) adds21 audited entries to
the earlier17 prerequisites and11 scope-run theorems. Strict current root and
public21+11+110 audits pass Lean4.36.0. M5 arguments, M6 nested order and M7 bounds
remain open. H07 stays open and33 original leaves remain; actual saved-record
provenance does not establish the collector argument transitions or bounds.

The [actual collector-read prerequisites](wasm-collector-read-history.md) verify
local lookup/exact successor and a supplied read-prefix parent history, plus the
whole saved suffix marker base. The starting read configuration and at least
three actual records are explicit prefix-theorem premises; this does not check
M5. Derive the whole-suffix marker invariant and its association with the same
observed invocation next.

The [actual application child history](wasm-application-child-history.md) adds
19 audited entries. M4's actual saved suffix necessarily supplies four actual
Evlis-prefix records, with no new record-count/start/child-success premise. The
same original journal contains chronological caller20/save/Evlis17/collector16
records and retains the actual projected prefix/suffix and owned slice. Complete
Core/typed-host child boundaries and actual call phases supply the next steps;
both child completions, set4, Apply19, set5 and collector arguments remain open.
Current root and public19+16+21+11+110 entries pass strict OD Lean4.36.0. This is
progress within M5; H07/M5–M7/all33 original leaves remain open.

The [actual Evlis result history](wasm-application-result-history.md) adds24
entries. The SAME original journal now retains caller20/save/Evlis17/completion/
set4/collector16 chronology, actual parent completion/write records, precise
completion embedding, actual local4 result, real Apply start and remaining
owned run. Child success and assignment slot presence are derived from actual
steps/suffix, with no new seed/count/initial-slot premise. Strict integrated
OD root/public24+19+16+21+11+110 entries pass. M5 still requires actual Apply
reads/call/entry/completion, set5 and collector arguments; H07/M5–M7/all33 remainopen.

## Immediate dependency order

1. Use the verified M5 SAME saved-count/Apply-result collector association to derive nested active-mark order across Evlis/Apply/GC and their return contexts.
2. Derive application20 numerical mark bounds at every actual prefix, without a new seed restriction or successful future-execution premise.
3. Prove allocator bounds for every real prefix, including guards, ensure, writes and failures.
4. Prove copy/collector mark/base/next/scratch bounds for every real prefix and return/failure branch.
5. Audit original wrapper/metadata admission hypotheses and derive the numerical facts required by each signed host mutation boundary. The existing count≤limit≤1m bridge is sufficient; its premise is not yet universal.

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


## Current collector-argument acceptance

[The actual collector arguments](wasm-collector-arguments.md) now verify M5.
For every specified observed collect16 in the SAME original initialized-call
JournalRun, its exact two-argument embedding uses the saved pre-Evlis global1
count and the actual Apply result. Original chronological caller/save/Apply
completion/set5/read3/read5/call16/collector parent records, exact projections
and both caller slots are retained. The actual allocated collector has two
inputs, six locals and one result. Its empty passive suffix excludes another
later direct16 in the same scope, including unrelated nested collectors.

Nine modules add15 strict entries; current root/new15+previous201 audit targets
are verified with exact source/output hashes on OD Lean4.36.0. M1–M5 are now
verified; M6 nested active-mark order and M7 numerical bounds remain open.
H07 and all33 original leaves remain open. No initial-slot/count/seed/future
child-success premise or growth determinism was introduced. Earlier M5-open
progress notes above are historical milestones superseded by this acceptance.

Work aided by Muse Spark and Codex.


## Current active-mark temporal provenance

[Active nested marks](wasm-active-mark-origins.md) now add14 audited entries.
EVERY actual native20 prefix is pre-save or contains its real five-step save
and preserved current local3, without a future collector or child-success
premise. Every active descendant at any specified prefix of the SAME original
M4 saved suffix has its entry and complete current trace within those post-save
parent records. Original chronological caller20/outerSave/childEntry/outerCollect
records, actual parent steps and exact collector scope are retained. Active
child20 frames are pre-save or have original outerSave/childEntry/childSave
chronology, actual global1/save embedding and preserved current mark.

This proves temporal provenance, not numerical mark order or bounds. M1–M5
remain verified; M6/M7/H07/all33 original leaves stay open. Strict current root,
new14 and previous216 related entries pass OD Lean4.36.0 with exact source/output
hashes and standard axioms. All initial seeds, actual Core/typed-host prefixes,
both growth outcomes and the full original source scope remain.

Work aided by Muse Spark and Codex.


## Current unsigned count prerequisites

[Unsigned allocation and collector arithmetic](wasm-unsigned-count-arithmetic.md)
adds10 audited operation-level entries. Every supplied actual unsigned
comparison/add/subtract/reset reduction has its exact result with an arbitrary
passive tail. A nonzero actual comparison gives unsigned room and a
nonwrapping increment without an initial_count or constructor-limit bound.
Collector difference/reset bounds retain explicit mark/base/newCount order
premises. Exact decoded fragments identify the following count writes; their
execution and the required guard-return/history association remain open.

The current root and new10-entry audit are checked on OD Lean4.36.0, with exact
source/output receipts; previous230 entries are unchanged. M1–M5 stay verified;
M6/M7/H07 and all33 original leaves stay open. Full source/admission/host scope
and UNKNOWN handles remain preserved.

Work aided by Muse Spark and Codex.


## Current require guard history

[Actual require before a caller count write](wasm-require-guard-history.md) adds13
audited entries. Caller opcodes are located through labels without entering
nested local children. EVERY supplied actual projected continuation from call5
to the same caller's setGlobal1 source contains the real require entry and empty
return. Zero require's eight actual Core steps reach abort4, which has no normal
browser response. The same continuation therefore derives a nonzero guard;
alloc's actual unsigned comparison then derives room and a nonwrapping
successor without supplied initial_count/room/future-success premises.

Five modules/current root/new public audit pass OD Lean4.36.0 with7 exact
source/output pairs and standard axioms. Previous240 entries are unchanged and
not rerun; cumulative253. Actual later add/write operand identity, copy-phase
count order and active numerical mark bounds remain open. M1–M5 stay verified;
M6/M7/H07/all33 original leaves and the full original scope remain open.
UNKNOWN handles, Goal/status/model, main and personal CI remain unchanged.

Work aided by Muse Spark and Codex.


## Current saved count write

[Saved allocation index at the actual count write](wasm-saved-count-write.md)
adds21 audited entries. Actual caller local2 is preserved from the real save
through arbitrary decoded alloc-tail prefixes. The same comparison/require/
read/add/write records derive the saved operand, unsigned room, nonwrapping
successor and exact successful global update. Initial slot/global presence,
room, nonzero and future success are not additional initial premises.

Four modules/current root/public audit have6 exact source/output pairs on OD
Lean4.36.0. Previous253 entries remain unchanged and are not rerun; cumulative274.
Whole native12 journal phase association, old global equals saved index,
copy-phase count order and numerical mark bounds remain open. M1–M5 stay
verified; M6/M7/H07/all33 original leaves and the full original scope remain
open. UNKNOWN handles, native Goal/status/model, main and personal CI are
preserved.

Work aided by Muse Spark and Codex.


## Current native allocation save history

[Actual native allocation entry and saved count history](wasm-native-alloc-save.md)
adds9 audited entries. Every supplied actual native12 projected history to the
same caller's count-write source contains tick's real empty return, the actual
global1 read and local2 save. Native entry supplies the body/instance/four-local
frame; the save supplies slot presence. Actual read supplies the physical global
and saved value. No separate initial phase-shape/global-presence/future-return
premise is added by the entry theorem.

Four modules/current root/public audit have6 exact source/output pairs on OD
Lean4.36.0. Previous274 entries remain unchanged and are not rerun; cumulative283.
Full outer-journal native12 origin, later comparison/read/add/write phase
association, oldglobal identity, copy count order and numeric mark bounds remain
open. M1–M5 stay verified; M6/M7/H07/all33 original leaves remain open, with the
full original source/host/seed scope and all UNKNOWN handles preserved.

Work aided by Muse Spark and Codex.
