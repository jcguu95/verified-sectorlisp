# Actual Evlis completion and result assignment

This historical increment left H07/M5 open. The later
[collector-argument proof](wasm-collector-arguments.md) verifies M5 while M6/M7
and H07 remain open. These six modules add 24 audited entries that derive the actual
Evlis completion and setLocal4 record before every specified observed collector
in the same original initialized-call journal. The subsequent proof supplies the actual Apply19,
setLocal5 and collector-argument association.

## Arbitrary actual child execution

[ApplicationChildExit](../wasm-interpreter-proof/SectorLispWasm/ApplicationChildExit.lean)
adds five entries. A direct collector source is filled through labels only,
so a head child cannot expose this caller's collector, including when a nested
child invokes its own collector. Every actual projected run from a head child
to the specified direct16 therefore contains its real completion record. All
prior records form both the actual caller prefix and actual child prefix with
the SAME parent projections. The completion returns declared-arity constants
or a trap; the exact completion step, projection and remaining run are retained.

[ApplicationTrapHistory](../wasm-interpreter-proof/SectorLispWasm/ApplicationTrapHistory.lean)
adds seven entries. Actual flat and application-label trap propagation stays
trapped. The proof inverts every actual Core step, including label branches;
a pending typed-host context must have its actual callHost as the first
instruction, so it cannot run at a trapped first instruction. The resulting
invariant covers every actual BrowserRun and excludes the specified direct16
endpoint. No frame/table, seed, future-child-success or grow-determinism
premise is introduced.

[ApplicationChildReturn](../wasm-interpreter-proof/SectorLispWasm/ApplicationChildReturn.lean)
adds three entries. The actual remaining suffix to the SAME direct16 endpoint
rules out the trap alternative of the completion theorem. It derives actual
result constants and the single value of an arity1 child while retaining both
projected prefixes, exact parent completion record and remaining run. The same
record embeds down to the precise child-local source and returned constants.

## Actual result write and original journal

[CollectorLocalWrite](../wasm-interpreter-proof/SectorLispWasm/CollectorLocalWrite.lean)
adds five entries. Every actual setLocal reduction derives the necessary slot
bound, even with constant prefixes and arbitrary passive instructions. Actual
one-value assignments preserve their store/world and exact suffix, produce the
precise updated frame and store the consumed value in that slot. Qualified
successor uniqueness is used only at the nongrow/nontrap assignment opcode.
The slot bound is a conclusion of the supplied actual reduction; no initial
local-presence premise or alternative successful execution is substituted.

[ApplicationEvlisResult](../wasm-interpreter-proof/SectorLispWasm/ApplicationEvlisResult.lean)
adds two entries. Starting at M4's real saved configuration, the same mandatory
Evlis-entry prefix is followed by its actual child history, single-value
completion and setLocal4 record. Its exact completion embedding, write
projection, actual stored local4 value and real Apply starting configuration
are retained, together with the remaining ProjectedRun to the same specified
owned collector. The actual
[WAT](../sLispCompiler/browser-interpreter/interpreter.wat) lines 197–203 and
RepairedApplicationControl.applicationAfterEvlis agree with these stages.

[RecordedApplicationResult](../wasm-interpreter-proof/SectorLispWasm/RecordedApplicationResult.lean)
adds two entries. For every specified observed collect16 in the original actual
initialized-call JournalRun, the result contains the chronological sublist
`[caller20Record, saveRecord, evlis17Record, exitRecord, set4Record, collector16Record]`.
The save, exit and set4 are actual parent BrowserSteps in that SAME journal.
The actual Evlis entry, completion embedding, set4 projection, result local4,
real Apply start and remaining run to the innermost owned collector are retained,
as are M4's saved local3 and the collector's exact CoreSlice.

The generic initial-call theorem explicitly assumes index≠16. Its export
variant derives the restriction from the actual allocated descriptor. Initial
globals/memory remain arbitrary; all Core/typed-host child prefixes and both
memory.grow outcomes remain permitted. Child success is derived from the
specified observed collector's actual suffix, rather than added as a premise.

## Verification and remaining scope

All six modules, current root, public
[ApplicationResultHistory audit](../wasm-interpreter-proof/Audit/ApplicationResultHistory.lean)
with 24 entries and previous 19+16+21+11+110 entries pass strict official
Lean 4.36.0 on OD. These targets have no warnings, errors or sorry and use only
propext/Classical.choice/Quot.sound. Exact source/output hashes, source excerpts,
failed variants and successful receipts are retained privately.

At this earlier milestone M1–M4 were verified and M5 still needed actual read0/read4/read2/call19/invoke19,
Apply completion, setLocal5 and collector reads/invoke arguments in this SAME
history. M6 nested marks and M7 numerical bounds remain separate. H07 and all
33 original leaves stay open with the full original unbounded initial_count,
frozen READ/ReadFields, older metadata/raw PRINT aliases, all 18 source cases
and all allowed mixed-GC/success/failure/host outcomes. Source support, formal
verification, branch delivery and upstream acceptance remain separate. The
native Goal stays active on proof/wasm-interpreter; personal CI stays disabled.
Current M1–M5 verification is recorded in the linked collector-argument proof.

This work was aided by Muse Spark and Codex.
