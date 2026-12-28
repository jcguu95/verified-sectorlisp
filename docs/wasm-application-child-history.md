# Actual application child entries

H07/M5 remains open. Four modules add 19 audited entries for actual child
boundaries, native call phases and the mandatory first Evlis entry in the same
observed application history. They do not yet identify collector arguments
through both Evlis and Apply executions.

## Actual child boundary

[ApplicationChildBarrier](../wasm-interpreter-proof/SectorLispWasm/ApplicationChildBarrier.lean)
adds eight entries. Inverting actual Reduce_focus and inv_local isolates a head
child from the caller's passive suffix. The complete cases retain its actual
result values, trap, return context or inner reduction. The corresponding
application-label browser cases preserve the caller frame and either return
actual values/trap or retain the SAME action and exact child BrowserStep.
Typed-host steps retain their exact filled contexts, store and world updates.
`child_projection` composes the same parent record down to that child transition.

No successful-child premise or memory.grow determinism is used. This supplies
an actual boundary for arbitrary child behavior; the complete suffix argument
must still exclude discarded markers at the specified owned collector.

## Call phases and actual allocated closures

[ApplicationCallPhases](../wasm-interpreter-proof/SectorLispWasm/ApplicationCallPhases.lean)
adds four entries. Actual call resolution preserves constant arguments and the
passive suffix. Actual native invocation derives the exact child frame and body.
These generic primitives explicitly require the actual instance binding,
closure lookup and argument-count equality. Evlis17 and Apply19 specialize them
to two and three arguments and one result. Qualified successor uniqueness is
used only at the nongrow/nontrap call and invoke opcodes.

[ApplicationEvlisHistory](../wasm-interpreter-proof/SectorLispWasm/ApplicationEvlisHistory.lean)
adds five entries. Kernel-checked allocated closures identify Evlis17 with two
inputs, four locals and one result, and Apply19 with three inputs, seven locals
and one result. These agree with the actual
[WAT](../sLispCompiler/browser-interpreter/interpreter.wat) definitions at lines
134–145 and 158 onward and the decoded EvalBody/EvalCallBody definitions.

At M4's real post-save configuration, every supplied ProjectedRun to the specified
DirectInvoke16 must first execute getLocal1, getLocal2, call17 and invoke17. Each
record is derived from the actual run: a shorter run cannot already have the
specified direct16 endpoint. Actual reads supply their local lookups; the actual
initialized instance and allocated closure supply the call premises. The theorem
retains these SAME four records, their exact projected prefix, the actual Evlis
child entry and the remaining run to the SAME direct16 endpoint. It adds no
initial slot/value, record-count, numerical seed or future-child-success premise.

## Same original journal

[RecordedApplicationEvlis](../wasm-interpreter-proof/SectorLispWasm/RecordedApplicationEvlis.lean)
adds two entries. For every specified observed collect16 in the original actual
initialized-call journal, M4's saved suffix supplies the mandatory Evlis prefix.
The result retains the chronological sublist
`[caller20Record, saveRecord, evlis17Record, collector16Record]` in that SAME
journal. Both save and Evlis are actual parent BrowserSteps, the Evlis entry has
its exact source/result embedding, and the projected prefix/suffix, save embedding,
local3 value and innermost owned collector CoreSlice are retained.

The generic initial-call theorem explicitly requires index≠16. Its exported
variant derives this restriction from the actual allocated function export
descriptor. Initial globals/memory remain arbitrary and both growth outcomes
remain allowed. This concerns the Evlis17 entry owned by this application caller,
not an arbitrary Evlis invocation elsewhere in the journal.

## Verification and remaining scope

The four modules, current root, public
[ApplicationChildHistory audit](../wasm-interpreter-proof/Audit/ApplicationChildHistory.lean)
with 19 entries and previous 16+21+11+110 public entries pass strict official
Lean 4.36.0 on OD. These targets have no warnings, errors or sorry and use only
propext/Classical.choice/Quot.sound. Exact source/output hashes and failed and
successful receipts are retained privately.

M1–M4 stay verified. M5 still requires the actual child17 completion, setLocal4,
Apply19 entry/completion, setLocal5 and same collector-read argument history.
M6 nested mark order and M7 numerical bounds remain separate. H07 and all 33
original leaves remain open, including unbounded initial_count, frozen READ versus
ReadFields, older metadata/raw PRINT aliases, all 18 source cases and allowed
mixed-GC/success/failure/host behavior. Source support, formal verification,
branch delivery and upstream acceptance are recorded separately. Personal CI
stays disabled and the native Goal stays active on proof/wasm-interpreter.

This work was aided by Muse Spark and Codex.
