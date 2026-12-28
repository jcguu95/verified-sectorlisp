# Recorded application save in the same collector journal

H07 remains open. M4 is now verified: the same observed collect16 has a prior
caller20 entry and an actual local3 save step in its original parent journal.
Three formal modules add21 audited entries. The saved value survives to that
same innermost caller frame. Actual collector arguments, nested mark order and
numerical bounds still need proof.

## The missing link and resulting behavior

The earlier application proof split a real caller20 scope run at its save point,
but its origin invariant could forget which parent records executed the scope
steps. The new invariant retains an exact source/result projection for every
executed scope transition and a chronological sublist of the original records.
It can skip pure parent context rearrangements without inventing or reordering
any executed scope step. A different history with the same actions or endpoint
cannot replace the specified journal.

[JournalScopeHistory](../wasm-interpreter-proof/SectorLispWasm/JournalScopeHistory.lean)
adds15 audited entries. `Projection` retains the parent action, both stores and
worlds, and the exact CoreSlice to the scope source/result. `ProjectedRun`
retains each actual scope step together with that parent record. `NativeOrigin`
retains the observed native entry followed by its projected trace as a sublist
of the same parent journal. The induction covers actual Core and typed host
steps, including both memory.grow alternatives.

[ApplicationRecordedSave](../wasm-interpreter-proof/SectorLispWasm/ApplicationRecordedSave.lean)
adds3 audited entries. First-step inversion of the supplied projected run
extracts call3, invoke3, the hit4 host response, getGlobal1 and setLocal3. The
actual read supplies the successful logical-global lookup as a conclusion.
The fifth scope step supplies its real parent save record, exact prefix/suffix
and saved local3 at the observed direct collector. The native20 entry supplies
the instance, body and six slots; no new initial-slot or argument-count premise
is required. `save_projection` retains the actual parent CoreSlice down to
`[const value,setLocal3]` reducing to `[]`.

[RecordedCollectSave](../wasm-interpreter-proof/SectorLispWasm/RecordedCollectSave.lean)
adds3 audited entries. `owned_caller_trace` projects the stronger origins into
the SAME innermost old OwnedInvoke16 slice and derives its native entry20 using
the existing caller classification. `journal_observed_save` applies this to
EVERY specified observed collector record in an actual initialized-call journal.
Its conclusions retain the collector's actual parent prefix/step/suffix, the
caller entry and projected scope history, and a chronological sublist
`[callerEntry,saveRecord,collectorRecord]` of the original journal. The save record
belongs to the actual prefix before that collector, has a real parent step and
an exact setLocal3 leaf embedding. The saved value equals local3 in that same
caller frame; the collector's source/result CoreSlice is retained too.

## Original source and assumptions

The actual [application WAT](../sLispCompiler/browser-interpreter/interpreter.wat)
lines197–203 saves heap_count before Evlis and Apply and passes local3/local5 to
collect. The proof uses that exact native20 body and the existing pinned
Iris-Wasm invocation, label/local and setLocal rules. Qualified successor
uniqueness is used only at the nongrow/nontrap preamble instructions. Later
child executions and growth outcomes are unrestricted.

Initial globals and memory are arbitrary. Fixed funcs/tables and the caller's
actual initialized instance are the existing initial-call premises. The generic
initial-call theorem states index≠16 explicitly; `exported_journal_observed_save`
derives it from an actual allocated function-export descriptor. It does not
exclude an arbitrary generic initial16 call silently. Original older metadata
and wrapper admission obligations remain separate.

No new seed bound, global-presence, future child-success or collector-success
premise is added. Logical-global1 presence is derived from the real read. The
result is a saved Wasm value and its actual assignment/history; this does not
establish the remaining numerical mark bounds or identify the two collector
arguments.

## Verification and remaining scope

The existing official Lean4.36.0 and five fixed dependency pins are unchanged.
The three modules, integrated current root and public
[RecordedApplicationHistory](../wasm-interpreter-proof/Audit/RecordedApplicationHistory.lean)
with21 entries pass strict OD checks: no errors, warnings or sorry and only
propext/Classical.choice/Quot.sound. The earlier11-entry and110-entry public
audits are also checked. Source/output hashes and failed/successful receipts are
retained privately; completed or UNKNOWN jobs are not replayed.

M1–M4 are verified and M5–M7 remain open. H06 stays verified, H07 stays open and33
original leaves remain open. The original unbounded initial_count, frozen
READ/ReadFields distinction, old metadata, raw PRINT aliases, all18 source cases
and allowed mixed-GC/success/failure/host outcomes remain in the native Goal.
Source support, formal verification, branch delivery and upstream acceptance
remain separate. Personal GitHub CI stays disabled.

This work was aided by Muse Spark and Codex.
