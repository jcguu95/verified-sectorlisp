# Actual application mark: verified prerequisites and remaining gates

H07 remains open. The earlier17 declarations establish native20 entry/frame,
a finite save prefix and suffix preservation;11 further audited theorems prove
unavoidable saves in specified actual scope runs. The new
[recorded save proof](wasm-recorded-application-save.md) adds21 audited entries
that locate the save in the SAME original parent journal of the observed
collector. Actual collector arguments are now proved in the
[collector-argument acceptance](wasm-collector-arguments.md); nested order and
numerical bounds remain open.

## H07 proof milestones

These seven milestones refine H07; they do not add seven original requirements
or change the original34-leaf register. Five are verified and two remain open.

- [x] M1: derive the actual native20 instance, six locals, result arity1 and exact application body from a concrete native entry.
- [x] M2: construct the actual hit4/getGlobal1/setLocal3 prefix from that entry and a successful actual global lookup, retaining its store/world and saved value.
- [x] M3: preserve that saved local3 value through every specified actual suffix starting at the post-save application configuration, including nested Evlis/Apply/GC and both memory.grow alternatives.
- [x] M4: retain the real save point in the SAME chronological parent journal of every specified observed collect16, with its prior caller20 entry, actual setLocal3 CoreSlice, projected scope prefix/suffix and saved local3 at that same innermost caller.
- [x] M5: extract the actual getLocal3/getLocal5 argument transitions at that same collect16 slice and identify its argument with the saved count.
- [ ] M6: derive nested active-mark order through Evlis/Apply/GC and their return contexts.
- [ ] M7: derive the required numerical mark bounds at every relevant actual prefix without adding a new seed restriction or assuming successful future execution.

## Source and semantic correspondence

The repository's actual [application WAT](../sLispCompiler/browser-interpreter/interpreter.wat)
lines197–203 saves count before Evlis and Apply, then passes local3 and local5 to
collect. Its exact Lean body is
`[const32 4, call3] ++ applicationSaveMark ++ applicationEvlisCall ++ applicationAfterEvlis`
in [RepairedApplicationControl](../wasm-interpreter-proof/SectorLispWasm/RepairedApplicationControl.lean).
`applicationSaveMark` is `[getGlobal1,setLocal3]`; the post-save tail writes
locals4/5 and calls Evlis17, Apply19 and collect16.

The pinned Iris-Wasm semantics is
`elefthei/iris-wasm-lean@cbda7a8c9fb39f89b1e3ddcff22400fde26fd1ad`, preserved in
the [owner fork](https://github.com/jcguu95/iris-wasm-lean). Its `Wasm/Opsem.lean`
native invocation rule derives locals from actual arguments plus `nZeros` of the
closure's local types. Its setLocal rule requires an existing slot; getGlobal
uses actual instance and store lookup. `teeLocal` expands into a real setLocal,
so the write predicate tracks both. Label contexts preserve the current scope;
a nested local instruction owns a separate frame. Both memory growth rules are
included in the reduction induction.

[HostExecution](../wasm-interpreter-proof/SectorLispWasm/HostExecution.lean) uses
typed LLfill resumption and retains the outer frame. The actual hit3 import
records rule4, preserves the store, and yields `hitWorld world 4`, as used by
[HostImports](../wasm-interpreter-proof/SectorLispWasm/HostImports.lean).

## Exact verified claims

[NativeLocalSlots](../wasm-interpreter-proof/SectorLispWasm/NativeLocalSlots.lean)
adds10 declarations. `reduce_free`/`browser_run_free` preserve absence of direct
local3 writes in the current native scope. `reduce_slot`/`browser_run_slot`
preserve that frame's optional local3 value. `application_tail_free` verifies
the exact post-save application tail; `application_tail_slot` applies the
invariant to every specified real suffix starting there. Globals and memory
are arbitrary; neither child success nor count/capacity bounds are hypotheses.

[ApplicationMarkOrigins](../wasm-interpreter-proof/SectorLispWasm/ApplicationMarkOrigins.lean)
adds2 declarations. `allocated_application` checks the actual address20 closure.
`entry_shape` derives its instance, frame length6, arity1 and exact body from
`StatefulFrameOrigins.NativeEntry`. It analyses the actual reduction and its
contexts; no argument-count or initial-frame-size assumption is added.

[ApplicationMarkSave](../wasm-interpreter-proof/SectorLispWasm/ApplicationMarkSave.lean)
adds5 declarations. `saved_slot` and `save_steps` prove the actual assignment and
getGlobal/setLocal transitions. `application_prefix` constructs the finite
hit/read/save run, with explicit actual frame/store lookups. `entry_prefix`
derives the instance, slot bound and body from the actual native20 entry, so its
only additional store premise is `store.globals[1]? = some global`.
`application_suffix` preserves `global.val` along every specified real suffix
from that saved configuration.

[ApplicationPreambleRead](../wasm-interpreter-proof/SectorLispWasm/ApplicationPreambleRead.lean)
adds7 audited theorems. An actual getGlobal1 reduction supplies the successful
`sglobVal` lookup as a conclusion, including label contexts and typed browser
steps. A missing lookup has no actual successor at that phase. Exact successor
proofs use the foundation's qualified determinism result only at the nongrow,
nontrap preamble instruction; later growth alternatives remain unrestricted.

[ApplicationPreambleHistory](../wasm-interpreter-proof/SectorLispWasm/ApplicationPreambleHistory.lean)
adds4 audited theorems. `observed_save` proves that every specified actual caller20
scope run reaching a direct collect16 invocation contains the real hit/read/save
prefix. It returns the exact action split, both actual subruns and local3 at the
observed slice. `entry_observed_save` derives the frame and slot from the actual
native20 entry. No global-presence, future child-success or numeric-bound premise
is added. `owned_observed_save` retains the same observed caller entry record,
parent CoreSlice, direct invocation and scope action list from
[collector origins](wasm-collect-invoke-origin.md), together with its save split.

Those scope-run conclusions alone did not locate the save as a parent record.
The [recorded application save](wasm-recorded-application-save.md) now closes that
M4 gap. JournalScopeHistory retains actual scope steps with their parent
projections and chronological sublist. ApplicationRecordedSave extracts the
real fifth scope step and setLocal3 leaf. RecordedCollectSave retains the SAME
owned collector source/result slice and derives the chronological
`[callerEntry,saveRecord,collectorRecord]` sublist in its specified original
journal, together with the real save step and saved local3. The exported variant
derives the noncollect initial-index restriction from the actual descriptor.
No global-presence, child-success or numeric bound is assumed. M5 actual
getLocal3/getLocal5 arguments, M6 nested order and M7 numerical bounds remain open.

The [actual collector-read prerequisites](wasm-collector-read-history.md) add
16 audited entries: real local lookups with constant prefixes, the same three
parent read/call records and the full saved suffix marker base. The whole-suffix
marker invariant and same observed-collector association still need proof; M5
remains open.

## Verification and scope

The existing official Lean4.36.0 toolchain and five fixed dependency pins are
unchanged. All17 declarations, the current root and public
`Audit/ExecutionOrigins.lean` with110 dependency entries pass strict OD checking:
no errors, warnings or sorry, and only propext/Classical.choice/Quot.sound.
The two new modules separately pass the same strict checks, with all11
standard-axiom reports in [ApplicationSaveHistory](../wasm-interpreter-proof/Audit/ApplicationSaveHistory.lean).
The integrated current root and both public audits (11+110 entries) pass
strict OD checking with no errors, warnings or sorry and only standard axioms.
The three recorded-history modules, integrated current root and public21-entry
RecordedApplicationHistory audit also pass those checks; the earlier11+110
entries remain checked. M4 is verified and H07 remains open.
Private failed drafts and successful receipts are retained; completed jobs are
not replayed. Formal integration checks use the exact verified source bytes.

H06 stays verified, H07 stays open, and33 original leaves remain open. The
original seed's unbounded initial_count, frozen READ/ReadFields distinction,
older metadata, raw PRINT aliases, all18 source cases and all allowed mixed-GC
outcomes remain in scope. Source support, Lean verification, public delivery and
upstream acceptance are separate. The native Goal remains active on
`proof/wasm-interpreter`; personal GitHub CI stays disabled.

This work was aided by Muse Spark and Codex.


The [actual application child history](wasm-application-child-history.md) adds19
audited entries for complete Core/typed-host child boundaries, actual native
call phases and the mandatory Evlis17 entry from M4's real saved suffix. Every
specified observed collector retains its SAME original chronological caller20/
save/Evlis17/collector16 records and actual projected Evlis prefix/suffix. No
record-count, initial-slot/value, future-child-success or numeric-seed premise
is introduced. The integrated root and public19+16+21+11+110 entries pass strict
OD Lean4.36.0. M5 still requires Evlis/Apply completions, set4/set5 and the actual
collector reads; M1–M4 stay verified and H07/M5–M7/all33 original leaves stay open.


The [actual result history](wasm-application-result-history.md) adds24 entries.
Every specified original-journal collector has its SAME chronological caller20/
save/Evlis17/completion/set4/collector16 records, actual parent steps/completion
embedding/write projection, local4 result, real Apply start and remaining owned
run. Trap is excluded by the supplied actual suffix; child success and assignment
slot presence are conclusions, with no new seed bound. Strict OD root/public
24+19+16+21+11+110 entries pass. M5 still needs Apply/read/set5/collector arguments;
M1–M4 stay verified and H07/M5–M7/all33 original leaves stay open.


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
