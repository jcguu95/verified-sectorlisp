# Actual collector arguments in the original journal

H07/M5 is now proved: every specified observed collector16 in the original
initialized-call journal takes the saved pre-Evlis count and the actual Apply
result as its two arguments. M6 nested active-mark order and M7 numerical bounds
remain open, as do H07 and all 33 original leaves.

## Exact argument and parent-record association

[RecordedCollectorArguments](../wasm-interpreter-proof/SectorLispWasm/RecordedCollectorArguments.lean)
retains the chronological original parent sublist
`[caller20, save3, applyExit, write5, read3, read5, call16, collector16]`.
Every save, completion, assignment, read and call is an actual BrowserStep in
that same JournalRun. The saved value has its actual global1 lookup and exact
setLocal3 embedding. The Apply completion and setLocal5 retain exact parent
projections, a full actual Apply prefix and its single returned value.

The specified collector record embeds down to precisely
`vToEList [savedValue, result] ++ [invoke16]` and the exact created collector
child frame/body. Its current caller has local3 equal to that saved value and
local5 equal to the same actual Apply result. The generic initial-call theorem
has explicit initialized funcs/tables/caller maps and index≠16; the export
variant derives that restriction from the actual allocated export descriptor.
Initial globals/memory are arbitrary. No count bound, initial local-slot
presence, future child success or chosen successful execution is assumed.

## Mandatory actual phases

[ApplicationApplyHistory](../wasm-interpreter-proof/SectorLispWasm/ApplicationApplyHistory.lean)
derives mandatory read0/read4/read2/call19/invoke19 parent records and the actual
Apply19 entry. [ApplicationApplyResult](../wasm-interpreter-proof/SectorLispWasm/ApplicationApplyResult.lean)
derives its actual child completion, setLocal5 and collector-read start from the
same suffix to the specified direct16. Actual child Core/typed-host histories
and both memory.grow outcomes remain permitted. Successful child return and
assignment-slot presence are conclusions of those supplied actual steps.

[CollectorArgumentHistory](../wasm-interpreter-proof/SectorLispWasm/CollectorArgumentHistory.lean)
derives the mandatory read3/read5/call16 records, successful actual lookups and
two-constant invoke16 source. [CollectorInvokeStop](../wasm-interpreter-proof/SectorLispWasm/CollectorInvokeStop.lean)
proves its remaining projected run is empty: invoking collector16 with no
passive caller suffix leaves a caller scope free of direct16. The invariant
uses actual frame/table prefixes and treats nested child locals as separate
scopes. A later nested collector cannot replace the specified invocation.

[ScopeSourceLift](../wasm-interpreter-proof/SectorLispWasm/ScopeSourceLift.lean)
uses only the supplied source slice to lift a known native step to its parent.
[CollectorArgumentEmbedding](../wasm-interpreter-proof/SectorLispWasm/CollectorArgumentEmbedding.lean)
compares that lifted step with the same actual parent record and derives its
exact result and two-argument embedding. Qualified successor uniqueness is
used only at the nongrow/nontrap invoke16 opcode. The actual allocated closure
is kernel-checked as two inputs, six locals and one result, matching the shipped
[WAT](../sLispCompiler/browser-interpreter/interpreter.wat) lines 120–133.
The application phases match lines 197–203.

[SavedApplicationPrefix](../wasm-interpreter-proof/SectorLispWasm/SavedApplicationPrefix.lean)
retains the full actual Evlis-return/setLocal4 prefix from the M4 saved state to
the real Apply start. [ApplicationCollectorArguments](../wasm-interpreter-proof/SectorLispWasm/ApplicationCollectorArguments.lean)
combines that derived Apply suffix with both actual collector reads. This
preserves original parent chronology rather than substituting a selected run.

## Verification and preserved scope

Nine modules add 15 strict audited entries. Current root, the public
[CollectorArguments audit](../wasm-interpreter-proof/Audit/CollectorArguments.lean)
and previous 201 public entries are checked on OD using the existing official
Lean 4.36.0 and pinned dependencies. Exact source/output hashes, source excerpts,
failed variants and successful receipts are preserved privately; validation
requires no errors, warnings or sorry and only standard axioms.

M1–M5 are verified. This does not close H07, establish nested mark order or derive
numerical bounds. The full original unbounded initial_count, frozen READ versus
ReadFields, older metadata/raw PRINT aliases, all 18 source cases and every
allowed mixed-GC/success/failure/host outcome remain in scope. Source support,
formal verification, branch delivery and upstream acceptance are separate.
Native Goal/status/model are unchanged; personal CI remains disabled.

This work was aided by Muse Spark and Codex.
