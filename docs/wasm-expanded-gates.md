# Expanded WASM acceptance gates

This register expands the remaining roadmap into reviewable work. The original
16 open boxes comprise5 parent duties and11 child duties; they overlap. The
[roadmap](../progtree/interpreter-wasm.md) retains those requirements and34 leaf
gates. H06 is now verified:33 leaves remain open,49 open boxes include ancestors,
and55 boxes are checked (the original54 plus H06). These are accounting counts,
not a completion percentage or time estimate. Every leaf statement below is
preserved verbatim; stable IDs, dependencies and acceptance artifacts clarify
its meaning. Splitting a requirement does not prove it. H06 is closed by actual
source/Lean evidence, documented in its acceptance record.

## Evidence and completion policy

For each gate record: the exact source/version and location actually read;
the intended and actual hypotheses/conclusions; the Lean declarations and strict
OD verification receipt; and the branch commit and persistent checkpoint.
Source support, kernel verification, public delivery and upstream acceptance are
separate fields. A private verified draft is evidence for its stated theorem,
not a published module or a complete parent obligation. Dependencies below are
the present proof order; source comparisons may reveal a need for mutual proof
or a revised dependency. A revision must preserve the original requirement.

Existing [verified prerequisites](wasm-proof-checklist.md) include the published
historical count-write association (5 public declarations, combined 66 audit).
The caller/scope and invocation modules add24 verified formal declarations;
SeededCountWrite adds3 more, with current root/combined93 audit passing. The same
actual collector/caller20/argument slice and arbitrary-seed count-write origin
are established. H06 is verified; next is H07 temporal application20 local3
provenance/saved mark, then H08–H11 numeric prefix and host-boundary invariants.

The original [wrapper](../sLispCompiler/browser-interpreter/interpreter.js)
lines 35–85 includes warmup, option bounds, seed, parse and evaluate. In particular,
seed writes supplied initial_count and memory/globals; the constructor's
heap_limit check alone does not establish count≤heap_limit for every seeded
prefix. H10 remains an admission/proof obligation. The
[application body](../sLispCompiler/browser-interpreter/interpreter.wat)
lines 197–203 saves mark before Evlis and Apply. H07 requires its temporal
provenance in the same actual invocation, not just this static body observation.

The frozen READ/ReadFields choice and refinement direction remain pending.
Original older metadata, all 18 cases, raw PRINT aliases, all allowed mixed-GC
outcomes and both memory.grow alternatives remain in scope. The successful
scope uses the accepted non-exhaustion assumption; completing all additional
failure gates is not silently made a new premise of that theorem.
UNKNOWN jobs and completed experiments are preserved without replay. The native
Goal stays active; work remains on proof/wasm-interpreter, away from main.

## Original source correspondence — 3 open leaves

<a id="s01"></a>

### S01 · Open

**Preserved requirement:** Fix the original READ specification and refinement direction against the frozen-field and PRINT-alias gaps; record which original claims are supported without silently changing metadata, aliases or mixed-GC scope.

**Dependencies / inputs:** none; retain the pending source/direction question.

**Acceptance artifact:** A declaration-level specification comparison: frozen READ versus ReadFields, admitted PRINT aliases and each refinement direction. Record unsupported claims without selecting a replacement specification.

<a id="s02"></a>

### S02 · Open

**Preserved requirement:** Establish the required raw original all18 source certificates, comparing each branch's assumptions, state, ordered effects and permitted outcomes with the actual source rules.

**Dependencies / inputs:** S01, R02, R04, R06.

**Acceptance artifact:** An all 18 case ledger and source-only certificate construction under the chosen original rules; compare state, metadata, costs, effects and every permitted outcome. Recursive certificates and future machine runs must be derived.

<a id="s03"></a>

### S03 · Open

**Preserved requirement:** Compose the complete original source correspondence with the full program theorem; finite carried-source certificates alone do not discharge this gate.

**Dependencies / inputs:** S02.

**Acceptance artifact:** Compose original READ and the all 18 source correspondence with the program boundary, retaining the same states and separate parser/evaluator streams; identify remaining scalar and host assumptions explicitly.

## Actual failure triggers — 8 open leaves

<a id="f01"></a>

### F01 · Open

**Preserved requirement:** Enumerate the remaining recursive-call/list-tail fuel-failure sites against actual native bodies; distinguish already verified paths from still uncovered callers.

**Dependencies / inputs:** none.

**Acceptance artifact:** Read the actual native bodies and list every remaining recursive and list-tail fuel site, its enclosing call and existing coverage. A coverage inventory completes only this enumeration gate.

<a id="f02"></a>

### F02 · Open

**Preserved requirement:** Construct the remaining post-recursion exhaustion executions through the enclosing native calls, including their exact guards, local returns and abort state.

**Dependencies / inputs:** F01.

**Acceptance artifact:** Construct actual executions from a successful recursive prefix to each remaining exhaustion site and through enclosing guards/local contexts, ending in the specified abort rather than an invented normal return.

<a id="f03"></a>

### F03 · Open

**Preserved requirement:** Prove that every constructed exhaustion path retains all earlier successful store, output, event and write changes, with no synthetic normal resumption.

**Dependencies / inputs:** F02.

**Acceptance artifact:** For each constructed exhaustion path, derive final store/output/events/writes from the same successful prefix and abort execution, including earlier successful recursive work.

<a id="f04"></a>

### F04 · Open

**Preserved requirement:** Connect remaining reader/input guards through their complete READ native callers, preserving exact reason/detail and the preceding state.

**Dependencies / inputs:** none.

**Acceptance artifact:** Construct each remaining reader/input guard through its full READ caller with exact reason/detail, preceding state and suspended continuation.

<a id="f05"></a>

### F05 · Open

**Preserved requirement:** Connect remaining association, binding and parameter guards through complete actual callers rather than stopping at isolated guard bodies.

**Dependencies / inputs:** none.

**Acceptance artifact:** Construct association/binding/parameter failures through the complete enclosing native callers, retaining argument checks, prior effects and exact abort state.

<a id="f06"></a>

### F06 · Open

**Preserved requirement:** Connect remaining evaluator and condition guards through their recursive native caller contexts.

**Dependencies / inputs:** none.

**Acceptance artifact:** Construct evaluator/condition guard failures through recursive Eval/Evlis/Evcon/Apply contexts with the same caller state and precise failure observation.

<a id="f07"></a>

### F07 · Open

**Preserved requirement:** Connect remaining GC guards through copy/collect and their actual enclosing callers, including previously successful recursive work.

**Dependencies / inputs:** none.

**Acceptance artifact:** Construct copy/collect guard failures through their enclosing callers, including effects of prior successful recursive copying and both memory-growth alternatives where encountered.

<a id="f08"></a>

### F08 · Open

**Preserved requirement:** Connect remaining PRINT guards through recursive object/name/list native callers; retain exact prior output and failure state.

**Dependencies / inputs:** none.

**Acceptance artifact:** Construct remaining recursive object/name/list PRINT guard failures, preserving earlier output, caller contexts and exact failure state.

## Accumulated host effects and resource invariants — 10 open leaves, H06 verified

<a id="h01"></a>

### H01 · Open

**Preserved requirement:** Carry each remaining failed import through the complete READ31 call, retaining its successful earlier scan/read/host prefix.

**Dependencies / inputs:** none.

**Acceptance artifact:** Instantiate host-fault context composition at every remaining READ31 import site using the actual successful scan/read/host prefix; preserve pending continuation and full effects.

<a id="h02"></a>

### H02 · Open

**Preserved requirement:** Carry failed imports through each remaining recursive Eval/Evlis/Evcon/Apply caller edge and return context.

**Dependencies / inputs:** none.

**Acceptance artifact:** Instantiate failed imports at each remaining recursive Eval/Evlis/Evcon/Apply edge and actual return context, using actual bindings and the successful preceding execution.

<a id="h03"></a>

### H03 · Open

**Preserved requirement:** Combine those complete caller executions with exact accumulated store/output/events/writes and the admitted host-failure observation.

**Dependencies / inputs:** H01, H02.

**Acceptance artifact:** Combine complete caller paths with an admitted host-failure observation and derive the exact accumulated store/output/events/writes; failure has no synthetic normal reply.

<a id="h04"></a>

### H04 · Open

**Preserved requirement:** Complete remaining recursive PRINT/name/list host-failure caller executions, including ordered mutation failures after earlier writes.

**Dependencies / inputs:** none.

**Acceptance artifact:** Complete PRINT/name/list host-failure paths, including ordered mutation failures after prior writes; derive effects from the actual ordered host operations.

<a id="h05"></a>

### H05 · Open

**Preserved requirement:** Complete remaining GC and enclosing caller host-failure executions, retaining all earlier copy/collect work and mutation effects.

**Dependencies / inputs:** none.

**Acceptance artifact:** Complete GC and enclosing caller host-failure paths after successful copy/collect work, preserving mutation order, state and suspended native contexts.

<a id="h06"></a>

### H06 · Verified (native entry/opcode origin)

**Preserved requirement:** Extract correlated native entry/address and frame/code evolution histories for every active child local frame; derive actual count-writing owner/PC12 or16 rather than merely inspecting the closure table.

**Dependencies / inputs:** published JournalCountWrite and actual caller extraction.

**Acceptance artifact:** Retain the same direct count-write leaf, native entry12/16, historical invocation slice, chronological parent journal and stateful scope. Complete actual opcode/call-site provenance; a table-membership result alone is insufficient.

**Accepted evidence:** [H06 clause-by-clause source and theorem comparison](wasm-seeded-count-write.md): every actual seeded journal retains all active native origins; the same direct count-write opcode/context has entry12/16 and a fully correlated historical parent/scope history. Strict formal module/root/combined93 audit pass. Temporal application20 local3/call-site/mark duties remain H07.

<a id="h07"></a>

### H07 · Open

**Preserved requirement:** Derive application20 local3's saved pre-Evlis count and its bounds through nested Evlis/Apply/GC, using the actual collect16 caller and return contexts.

**Dependencies / inputs:** H06; actual collect16 caller20 extraction.

**Acceptance artifact:** At the same actual collect16 call, derive application20 local3 from the count saved before Evlis, prove its survival across Evlis/Apply/GC and derive the required nested-mark order and bounds.

**Milestones and current evidence:** [Seven H07 milestones](wasm-application-mark.md)
separate actual entry/frame, finite save-prefix construction, suffix preservation,
unavoidable save-point passage, the same collector arguments, nested order and
numerical bounds. M1–M4 are verified. The earlier17 declarations and11 scope-run
theorems are strengthened by the [recorded save proof](wasm-recorded-application-save.md)
with21 audited entries: the SAME caller entry/save/collector records have a
chronological sublist in the original journal, with an actual save CoreSlice and
projected prefix/suffix. Strict current-root/public21+11+110 checks pass. M5–M7
remain open. These refine H07 without altering its requirement or closing it;
the original register remains33 open.

<a id="h08"></a>

### H08 · Open

**Preserved requirement:** Prove alloc12 count/frontier bounds at every actual prefix, including guard/ensure/write failures and both memory.grow alternatives.

**Dependencies / inputs:** H06; actual initial-store admission.

**Acceptance artifact:** Prove alloc12 count/frontier invariants at every actual prefix and return/failure branch, including guard, ensure, writes and both memory.grow alternatives; do not assume successful future execution.

<a id="h09"></a>

### H09 · Open

**Preserved requirement:** Prove copy15/collect16 active mark/base/next/scratch bounds and count replacements at every actual prefix, including recursion, early return and failures.

**Dependencies / inputs:** H07, H08.

**Acceptance artifact:** Prove copy15/collect16 mark/base/next/scratch invariants and count replacements through recursion, early return and failure, including both memory.grow alternatives.

<a id="h10"></a>

### H10 · Open

**Preserved requirement:** Combine initialization, both count writers and host global frames into count≤accepted limit≤1m at every real interpreter prefix, then derive the JavaScript signed-count connection.

**Dependencies / inputs:** H08, H09; original wrapper/seed admission audit.

**Acceptance artifact:** Derive the signed JavaScript boundary facts from actual initialization/seed and every prefix. Audit whether count≤accepted limit≤1m is supported over the original scope; preserve any unsupported universal claim as open rather than imposing a new seed restriction.

<a id="h11"></a>

### H11 · Open

**Preserved requirement:** Discharge every admitted ordered mutation/limit outcome at the actual interpreter boundary and retain exact output/events/writes on failure without normal resumption.

**Dependencies / inputs:** H03, H04, H05, H10.

**Acceptance artifact:** Instantiate every admitted ordered mutation/limit outcome at the actual interpreter boundary, deriving complete effects and failure observations without normal resumption.

## Original raw fields and mixed GC — 6 open leaves

<a id="r01"></a>

### R01 · Open

**Preserved requirement:** Prove the required connection from corrected READ field updates and carried records to the actual original metadata witnesses; document unsupported equality claims.

**Dependencies / inputs:** S01 for the final specification choice.

**Acceptance artifact:** Compare corrected READ field updates and carried records with actual original metadata witnesses. Prove the required relation or document its gap; do not assert equality with arbitrary older witnesses.

<a id="r02"></a>

### R02 · Open

**Preserved requirement:** Propagate that original metadata relation through the required READ/Eval/Apply callers without replacing arbitrary original witnesses by canonical ones.

**Dependencies / inputs:** R01.

**Acceptance artifact:** Transport that original metadata relation through complete READ/Eval/Apply callers while retaining arbitrary admitted original witnesses and exact state/effects.

<a id="r03"></a>

### R03 · Open

**Preserved requirement:** Cover allowed raw PRINT words and large-heap aliases against actual decoder/native PRINT behavior, including noncanonical pointer cases.

**Dependencies / inputs:** none.

**Acceptance artifact:** Read actual decoder/native PRINT behavior for all admitted raw words and large-heap aliases; construct coverage and exact result/output facts including noncanonical pointers.

<a id="r04"></a>

### R04 · Open

**Preserved requirement:** Prove the claimed original output/result correspondence over that full raw-pointer scope; preserve any source gap instead of inferring arbitrary equality from canonical results.

**Dependencies / inputs:** R03, S01.

**Acceptance artifact:** Prove the claimed original result/output correspondence over the full admitted raw-pointer domain; record any differing admitted branches and their effect on the selected refinement direction.

<a id="r05"></a>

### R05 · Open

**Preserved requirement:** Establish shared state/metadata invariants for every allowed mixed-GC outcome, retaining the original older-metadata scope.

**Dependencies / inputs:** none.

**Acceptance artifact:** Establish shared state/metadata invariants for every allowed mixed-GC outcome, checking closure/reachability assumptions and retaining arbitrary original older metadata.

<a id="r06"></a>

### R06 · Open

**Preserved requirement:** Propagate those invariants through all required recursive source/machine callers, not only the finite carried-source simulation.

**Dependencies / inputs:** R05, R02, R04.

**Acceptance artifact:** Transport those invariants through every required recursive source/machine caller, with all admitted GC choices, original metadata and raw PRINT aliases retained.

## Final successful theorem — 6 open leaves

<a id="t01"></a>

### T01 · Open

**Preserved requirement:** Construct the full original all18 source/machine successful connection after the raw-field, metadata, mixed-GC and resource gates are discharged.

**Dependencies / inputs:** S02, R06, H10.

**Acceptance artifact:** Construct the full original all 18 successful source/machine connection, deriving child certificates/runs and resources under the accepted non-exhaustion scope.

<a id="t02"></a>

### T02 · Open

**Preserved requirement:** Compose all branches and recursive callers into the intended full non-exhaustion program theorem, with complete state and ordered observations.

**Dependencies / inputs:** T01, S03, T04.

**Acceptance artifact:** Compose all cases and complete recursive callers into the full non-exhaustion program theorem, with the same states and complete ordered observations. Complete failure coverage remains separately tracked.

<a id="t03"></a>

### T03 · Open

**Preserved requirement:** Tie the full theorem to the same shipped binary and actual initialized/restored store; derive its required bindings and initial invariants.

**Dependencies / inputs:** none.

**Acceptance artifact:** Connect the final boundary to the same shipped image, actual module/exports/import bindings, warmup and original seeded/restored store. Derive initial invariants without replacing seed metadata by warmup defaults.

<a id="t04"></a>

### T04 · Open

**Preserved requirement:** Instantiate the admitted host contract and complete ordered observations at that actual boundary rather than assuming an unrelated host or store.

**Dependencies / inputs:** T03, H10.

**Acceptance artifact:** Instantiate the admitted host contract and complete ordered observations at that same boundary; distinguish scalar resource duties from unrelated host/store assumptions.

<a id="t05"></a>

### T05 · Open

**Preserved requirement:** Read the final declaration and compare each actual hypothesis/conclusion with all original successful-scope requirements; retain unsupported or narrower claims as open.

**Dependencies / inputs:** T02, T03, T04.

**Acceptance artifact:** Read the final declaration and compare every actual hypothesis/conclusion with the original claimed successful scope; unresolved or narrower claims stay open.

<a id="t06"></a>

### T06 · Open

**Preserved requirement:** Verify the final root and axiom audit and publish a reproducible full-theorem entry in audit.md; keep Lean verification, public delivery and upstream acceptance distinct.

**Dependencies / inputs:** T05.

**Acceptance artifact:** Strictly verify the final modules/root and standard-axiom audit on OD, then publish the reproducible full-theorem entry in audit.md with source, Lean, delivery and acceptance evidence recorded separately.

## Work selection and handoff

Work on independent source/coverage inventories while a theorem-direction
question is pending. Prioritize existing upstream reviewer corrections if any
are received. The current native owner owns integration and acceptance; this
register neither delegates agents nor creates another Goal. Preserve the exact
source/environment, current receipts, next dependency and external UNKNOWN
handles in WORK-HANDOFF.md and OD persistent storage at handoff.

Public descriptions and commits are aided by Muse Spark and Codex. No personal
GitHub CI is introduced; required Lean verification remains on OD.
