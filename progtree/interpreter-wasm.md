# Our Sector Lisp interpreter, written in WebAssembly

This tree records the current proof status. Each completed item links to its proof source; [audit.md](../audit.md) supplies the checked `lean` commands. Earlier versions accumulated repeated and superseded unchecked milestones. The [previous detailed tree](https://github.com/jcguu95/verified-sectorlisp/blob/2a881e700e2ef7467e366a3f87cfd269e613d0f9/progtree/interpreter-wasm.md) remains in Git history.

## Raw-record evaluator continuation

- [x] Extend the common evaluator invariant to decoder-admitted raw fields —
  [RepairedRawEvaluationState](../wasm-interpreter-proof/SectorLispWasm/RepairedRawEvaluationState.lean).
  The full invariant carries the existing runtime, exact memory, ordered
  records and scanner pages. Complete READ31 establishes it; native CAR10/CDR11
  and alloc12 preserve it.
  [RepairedRawReadValue](../wasm-interpreter-proof/SectorLispWasm/RepairedRawReadValue.lean)
  also constructs full native31 from arbitrary runtime pending, including its
  actual pending reset and exact original parse observations.
  An actual collector result and explicit returned
  child encodings restore it through the existing collector frame.
- [x] Preserve this wider invariant through actual NIL, symbol and QUOTE entries —
  [RepairedRawEvaluationBase](../wasm-interpreter-proof/SectorLispWasm/RepairedRawEvaluationBase.lean) —
  and through full Apply19 ATOM, EQ, CAR, CDR and CONS —
  [RepairedRawPrimitives](../wasm-interpreter-proof/SectorLispWasm/RepairedRawPrimitives.lean).
  Source fetches and finite resource/host duties remain explicit. QUOTE and
  field results may be cell-valued; encodability does not assume allocation.
- [x] Derive the existing per-field width invariant from unsigned raw halfwords —
  [RawWordEncoding](../wasm-interpreter-proof/SectorLispWasm/RawWordEncoding.lean) and
  [RepairedRawFieldView](../wasm-interpreter-proof/SectorLispWasm/RepairedRawFieldView.lean).
  No whole-heap8192 bound or cell-liveness premise is added.
- [x] Extend the same raw-record recursive contract to saved-tail Evlis cons —
  [RepairedRawEvaluationEvlis](../wasm-interpreter-proof/SectorLispWasm/RepairedRawEvaluationEvlis.lean).
  The proof transports exact source keyboard-prefix effects and uniform child
  hypotheses through the actual caller and allocation, with the saved tail from
  before head Eval. It passes pinned Lean4.36.0 and standard-axiom audits.
  It is a compositional induction step, not certificate construction.
  [RepairedRawEvaluationSimulation](../wasm-interpreter-proof/SectorLispWasm/RepairedRawEvaluationSimulation.lean)
  defines the wider common contract;
  [the recursive transport audit](../audit.md#wasm-raw-record-recursive-transport)
  records its prefix/resource lemmas and uniform base/primitive entries.
- [x] Extend raw-record transport to current predicate/body/tail refetch in
  Evcon selected/skipped and full conditional Eval22 —
  [RepairedRawEvaluationEvconCases](../wasm-interpreter-proof/SectorLispWasm/RepairedRawEvaluationEvconCases.lean)
  and [RepairedRawEvaluationConditional](../wasm-interpreter-proof/SectorLispWasm/RepairedRawEvaluationConditional.lean).
  The compositional proofs use the same uniform child hypotheses and exact
  source keyboard trace, without an atom-only field map. They pass pinned
  Lean4.36.0 with standard-axiom audits; source certificate construction remains
  separate. [Verify the entries](../audit.md#wasm-raw-record-evcon-and-conditional-transport).
- [x] Derive finite source costs with decoder-admitted READ fields —
  [RepairedRawReadSource](../wasm-interpreter-proof/SectorLispWasm/RepairedRawReadSource.lean)
  and [RepairedRawPrimitiveCost](../wasm-interpreter-proof/SectorLispWasm/RepairedRawPrimitiveCost.lean).
  The proof preserves original parser frames and metadata witnesses, derives
  primitive costs and exact source keyboard/observation contracts, then uses
  existing all18 source-cost existence. Pinned Lean4.36.0 passes; machine
  certificates and original PRINT aliases remain separate obligations.
  [Verify the source entries](../audit.md#wasm-raw-read-source-costs-and-observations).
- [x] Extend raw-state induction steps through symbolic resolution and anonymous
  Apply, including actual lookup, Pairlis, current body fetches and caller return —
  [RepairedRawEvaluationResolve](../wasm-interpreter-proof/SectorLispWasm/RepairedRawEvaluationResolve.lean)
  and [RepairedRawEvaluationAnonymous](../wasm-interpreter-proof/SectorLispWasm/RepairedRawEvaluationAnonymous.lean).
  The compositional proofs retain uniform child hypotheses and finite binding
  ceilings, and pass pinned Lean4.36.0 with standard-axiom audits.
  [Verify the Apply entries](../audit.md#wasm-raw-record-apply-transport).
- [x] Derive raw-source heap growth, recursive child budgets and GC peak capacity from one parent tick/heap budget —
  [RepairedRawNodeResources](../wasm-interpreter-proof/SectorLispWasm/RepairedRawNodeResources.lean) and
  [RepairedRawGcSourceCertificate](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcSourceCertificate.lean).
  Exact finite car-first copy identity and the final name ceiling remain explicit;
  no future machine state, global child liveness or represented tree is assumed.
- [x] Construct raw named costs directly from all18 finite carried-source rules —
  [RepairedRawConcreteAnnotation](../wasm-interpreter-proof/SectorLispWasm/RepairedRawConcreteAnnotation.lean).
  The source carries exact records/names, decoder-admitted READ fields, finite
  executable car-first GC and PRINT's actual decoded AX result. No annotation,
  cost, resource certificate or machine execution is a premise. Arbitrary older
  metadata, original PRINT aliases and mixed-order GC correspondence remain open.
  [Verify these source-only entries](../audit.md#wasm-raw-source-budgets-and-carried-source-annotation).
- [x] Preserve exact raw field/record coherence and names, heap/field/result atom widths through all18 source rules —
  [RepairedRawFieldCoherence](../wasm-interpreter-proof/SectorLispWasm/RepairedRawFieldCoherence.lean),
  [RepairedRawCallAtomWidth](../wasm-interpreter-proof/SectorLispWasm/RepairedRawCallAtomWidth.lean).
  Raw READ derives its widths from original finite parsing and unsigned halfwords;
  no atom-only field map or global cell-liveness premise is added.
- [x] Construct every raw carried-source recursive certificate from source widths, one entry tick/heap budget and final atom/word ceilings —
  [RawConcrete.eval_source_certificate_exists](../wasm-interpreter-proof/SectorLispWasm/RepairedRawSourceCertificates.lean).
  Child certificates, GC peak and PRINT returned-pointer width are derived.
  The source retains finite executable car-first GC and actual decoded PRINT AX;
  arbitrary original metadata/PRINT aliases/mixed-GC correspondence remains open.
- [x] Construct actual initialized READ31, the exact host reset and full raw all18 Eval22 directly from finite raw carried-source execution —
  [RawConcrete.source_program](../wasm-interpreter-proof/SectorLispWasm/RepairedRawSourceProgram.lean).
  Named costs and recursive certificates are conclusions, with complete state and
  ordered observations supplied by the existing raw program execution contract.
  Scalar budgets/capacities remain explicit; this is not the full intended original
  metadata, PRINT-alias or mixed-GC theorem.
  [Verify all source-certificate/program entries](../audit.md#wasm-raw-source-certificates-and-actual-carried-source-program).
[RepairedRawGcEqExecution](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcEqExecution.lean)
connects two original mixed-order GC outcomes to complete actual EQ Apply19.
The plan bijection derives both heap operand fetches, preserving typed EQ,
full raw state, exact tick and host effects across distinct allocation orders.
Cell argument/rest pointers, old-prefix closure and the target raw runtime
state are explicit; initialized closure, atomic fields and all18 recursive
composition remain open. [Verify the actual EQ entry](../audit.md#wasm-mixed-gc-heap-correspondence-and-actual-eq).

[RepairedRawGcAtomicFetch](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcAtomicFetch.lean)
extends the mixed-order relation to every typed fetch, including raw atomic
fields and atom/NIL arguments, under an explicit old-atomic-pointer duty.
[RepairedRawGcClosure](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcClosure.lean)
derives source READ prefix closure from input heap validity and derives each
actual mixed-GC output's closure from its allocation layout and source prefix.
[RepairedRawGcThenEq](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcThenEq.lean)
constructs native16 from entry inputs and then full EQ in its exact returned
store, memory and host world, comparing with any original mixed-order outcome.
The concatenated native16/drop/EQ instructions also have one complete actual
execution. No post-GC runtime is supplied. The source prefix/atomic duties and finite
copy/peak resources remain explicit; their initialized all18 preservation,
metadata and PRINT aliases remain open.
[Verify these entries](../audit.md#wasm-mixed-gc-atomic-fetch-and-actual-collectoreq-continuation).

[RepairedRawSourceHeapFrame](../wasm-interpreter-proof/SectorLispWasm/RepairedRawSourceHeapFrame.lean)
derives exact entry-prefix agreement through all18 original raw named source
rules, retaining both GC orders and original PRINT aliases without heap
validity, child liveness or metadata stability premises. Original READ's input
heap validity and the two application children then derive the GC-input prefix
closure, returned heap closure and old-heap agreement. No child frame or output
closure is supplied. Actual initialization, original source annotation and
full machine correspondence remain separate.
[Verify the source frames](../audit.md#wasm-all18-raw-source-heap-frames-and-collection-closure).

[RepairedRawReadApplicationGcThenEq](../wasm-interpreter-proof/SectorLispWasm/RepairedRawReadApplicationGcThenEq.lean)
connects original READ and all18 raw named application children to actual
native16/drop/EQ, collecting their actual Apply result at the parent frontier.
READ and source frames derive both collector order and source prefix closure;
the GC-entry runtime uses the same final source names. No child frame,
collection closure or future machine run is supplied. Atomic old pointers,
GC-entry runtime/resources and binding remain explicit. Constructing the
children's machine runs and the full initialized/host connection remains open.
[Verify this bridge](../audit.md#wasm-original-read-and-all18-application-collectoreq-bridge).

The selected-fetch results in
[RepairedRawGcAtomicEqExecution](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcAtomicEqExecution.lean),
[RepairedRawGcThenEq](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcThenEq.lean) and
[RepairedRawReadApplicationGcThenEq](../wasm-interpreter-proof/SectorLispWasm/RepairedRawReadApplicationGcThenEq.lean)
require outside-interval decoded pointers only in the atomic pairs actually fetched; cell
operands and unused atomic fields impose no atomic duty. The earlier global-duty
results remain available as derived compatibility theorems.
[RepairedRawGcSelectedPrimitives](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcSelectedPrimitives.lean)
constructs full CAR, CDR and ATOM calls across either original mixed-GC outcome.
[RepairedRawGcAllocationContinuation](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcAllocationContinuation.lean)
constructs actual CONS, including two ticks and physical allocation, and retains
the entire two-sided heap field relation after allocation for later callers.
These selected-field and allocation results retain typed identity; they do not
establish initialized atomic duties, all recursive machine runs or the full host
contract. GC-entry runtime, old-prefix closure and physical resources remain
explicit where stated.
[Verify these continuations](../audit.md#wasm-selected-field-and-allocating-mixed-gc-continuation).

[RepairedRawGcOutsideFetch](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcOutsideFetch.lean)
derives selected typed pointer fixedness for the actual compacted interval,
including unallocated cells at or beyond its frontier. Old-pointer duties are
sufficient but are no longer required by the selected primitive/caller results.
The original decoder's numeric unsigned-load bounds are exactly related to this
typed interval condition; raw word width does not imply allocation or oldness.
[RepairedRawGcWordContinuation](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcWordContinuation.lean)
uses actual name-record bytes to discharge the typed atomic duties for full EQ
and original READ/all18 application to actual native16/drop/EQ. Numeric bounds
on the selected loads and actual runtime/resources remain explicit. Establishing
those bounds universally through initialization, raw cache/READ, metadata,
PRINT aliases and real recursive callers remains open.
[Verify these raw-word entries](../audit.md#wasm-outside-interval-raw-words-and-actual-collector-continuation).

- [ ] Complete the intended original source correspondence for raw all18 certificates
  and the full program theorem. The finite raw carried-source certificate/program
  results above do not complete original metadata, raw aliases, mixed-GC or
  success/failure correspondence.
  - [ ] Fix the original READ specification and refinement direction against the frozen-field and PRINT-alias gaps; record which original claims are supported without silently changing metadata, aliases or mixed-GC scope.
  - [ ] Establish the required raw original all18 source certificates, comparing each branch's assumptions, state, ordered effects and permitted outcomes with the actual source rules.
  - [ ] Compose the complete original source correspondence with the full program theorem; finite carried-source certificates alone do not discharge this gate.

The new source modules pass pinned Lean4.36.0 with `autoImplicit=false`;
[the audit entries](../audit.md#wasm-raw-record-evaluator-continuation) state
individual theorem assumptions and reproducible project commands.

## Completed finite successful-execution proof

- [x] Extend READ's actual field representation to every typed decoder-admitted atom/cell pair and derive native31 READ and CAR10/CDR11 calls from actual final RAM — [RepairedRawFieldView](../wasm-interpreter-proof/SectorLispWasm/RepairedRawFieldView.lean). The decoder domain matches native8 exactly, and all earlier atom-only fields are retained. Threading this wider map through all Eval/GC certificates remains open.
- [x] Derive exact READ/PRINT input/output observations directly through all18 carried-state rules, and retain both READ and Eval source traces in the program main — [RepairedRecordSourceObservations](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordSourceObservations.lean) and [source_program](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordSourceProgram.lean). Canonical PRINT results satisfy the original PRINT relation; refreshing READ fields retains original parsing, result, heap, cache, names and I/O.
- [x] Decode every section and all32 functions of the current4603-byte shipped binary — [RepairedWholeModule.decoded](../wasm-interpreter-proof/SectorLispWasm/RepairedWholeModule.lean).
- [x] Validate and instantiate that same module with deterministic imports/data writes — [RepairedData.shipped_instantiates](../wasm-interpreter-proof/SectorLispWasm/RepairedData.lean).
- [x] Derive the initialized heap/name bytes, original records, builtin table, closures and globals — [InitialData](../wasm-interpreter-proof/SectorLispWasm/InitialData.lean), [InitialBuiltins](../wasm-interpreter-proof/SectorLispWasm/InitialBuiltins.lean), [RepairedReadAtomicView](../wasm-interpreter-proof/SectorLispWasm/RepairedReadAtomicView.lean) and [RepairedEvaluatorProfiles](../wasm-interpreter-proof/SectorLispWasm/RepairedEvaluatorProfiles.lean). This covers the actual initialized31-name/12-builtin layout.
- [x] Execute actual browser warm-up and derive the restored full READ/Eval state for accepted settings — [RepairedBrowserWarmup](../wasm-interpreter-proof/SectorLispWasm/RepairedBrowserWarmup.lean) and [RepairedEvaluatorProfiles.evaluator_state](../wasm-interpreter-proof/SectorLispWasm/RepairedEvaluatorProfiles.lean).
- [x] Prove full finite READ, including cold scanner growth, new name bytes and the corrected record-derived atomic field view — [RepairedReadFieldSemantics](../wasm-interpreter-proof/SectorLispWasm/RepairedReadFieldSemantics.lean) and [RepairedRecordReadValue](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordReadValue.lean). The obsolete protected-domain invariant was disproved and replaced; it is not an unfinished obligation to assume.
- [x] Preserve source heaps, live results, atom widths, field coherence and word encodings through recursive calls; derive child resources and GC copy-space from source costs — [RepairedRecordWordEncoding](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordWordEncoding.lean), [RepairedRecordFieldCoherence](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordFieldCoherence.lean), [RepairedRecordCallBudgets](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordCallBudgets.lean) and [RepairedRecordNodeResources](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordNodeResources.lean).
- [x] Thread actual records/frontier through all18 carried-source Eval/Evlis/Evcon/Apply constructors and construct their exact named costs — [RepairedRecordConcreteSource](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordConcreteSource.lean) and [RepairedRecordConcreteAnnotation](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordConcreteAnnotation.lean). READ refreshes fields; PRINT decodes its actual AX word — [RepairedPrintWordDecode](../wasm-interpreter-proof/SectorLispWasm/RepairedPrintWordDecode.lean).
- [x] Construct every recursive source certificate from initial source invariants/input width, root tick budget and final atom/word ceilings — [eval_source_certificate_exists](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordSourceCertificates.lean). Child certificates, GC certificates, PRINT width and per-node resources are derived.
- [x] Discharge all18 constructors in the four complete actual machine/source mutual simulations, including primitives, Pairlis and car-first GC — [RepairedRecordCertifiedMutualSimulation](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedMutualSimulation.lean).
- [x] Construct full actual Eval22 simulation directly from finite carried-source Eval, with initialized READ supplying its initial source invariants — [source_eval_simulation and parsed_source_eval_simulation](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordSourceCorrectness.lean).
- [x] Compose actual initialized READ31, the exact host/cache boundary and complete Eval22, with common memory/state, ordered I/O and combined fuel/steps — [RecordConcrete.source_program](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordSourceProgram.lean). [Verify the main theorem and supporting entries](../audit.md#wasm-all18-source-certificates-and-actual-program).

These completed results concern finite carried-source execution with explicit root heap/tick budgets, final atom/word ceilings and actual input/fuel/memory/host/output capacities. Their correctness theorem constructs machine runs; it does not take named costs, recursive certificates, child runs or future machine states as premises.

- [x] Carry raw fields through ordinary Eval22/dynamic21 and application20, constructing actual collect16 from source car-first collection and exact peak capacity — [RepairedRawEvaluationApplicationCollected](../wasm-interpreter-proof/SectorLispWasm/RepairedRawEvaluationApplicationCollected.lean), [RepairedRawCollectorPeakSimulation](../wasm-interpreter-proof/SectorLispWasm/RepairedRawCollectorPeakSimulation.lean). Two uniform Evlis/Apply child hypotheses, source representation/heap ordering and capacities remain explicit; full all18 certificates and arbitrary mixed-GC correspondence remain open.

- [x] Construct full READ Apply19 with decoder-admitted raw fields, actual native31 pending reset and both caller returns from the original parser cost — [RepairedRawApplyRead](../wasm-interpreter-proof/SectorLispWasm/RepairedRawApplyRead.lean). Source/resource/host capacities remain explicit; uniform all18 source certificates remain open.

- [x] Discharge all18 branches of the four actual machine simulations with the full decoder-admitted raw-record state — [RepairedRawCertifiedMutualSimulation](../wasm-interpreter-proof/SectorLispWasm/RepairedRawCertifiedMutualSimulation.lean). All child IHs are discharged by source recursors; actual native16 collection and caller returns are constructed. Explicit source certificates, car-first GC compatibility and PRINT returned-pointer width remain premises; full intended certificate existence and raw alias/mixed-GC correspondence remain open.
- [x] Carry source names/costs/ordered observations through raw READ and original PRINT, and derive PRINT memory from current raw records — [RepairedRawNamedSourceProperties](../wasm-interpreter-proof/SectorLispWasm/RepairedRawNamedSourceProperties.lean), [RepairedRawNamedPrimitiveSource](../wasm-interpreter-proof/SectorLispWasm/RepairedRawNamedPrimitiveSource.lean), [RepairedRawPrintResult](../wasm-interpreter-proof/SectorLispWasm/RepairedRawPrintResult.lean). Only the actual returned PRINT pointer must fit AX, with no global 8192-cell heap restriction.

- [x] Construct both actual initialized READ31 and certified raw all18 Eval22 calls across the exact host/cache reset boundary — [RepairedRawParsedProgram](../wasm-interpreter-proof/SectorLispWasm/RepairedRawParsedProgram.lean), [RepairedRawParsedRead](../wasm-interpreter-proof/SectorLispWasm/RepairedRawParsedRead.lean). Separate parser/evaluator observations and combined fuel/steps retain the full raw-record state. Evaluator source certificates and scalar capacities remain explicit; full intended certificate existence and source correspondence remain open.

- [x] Construct actual collector/application from finite heap child-pointer bounds without global heap ordering — [RepairedRawEvaluationUnorderedCollection](../wasm-interpreter-proof/SectorLispWasm/RepairedRawEvaluationUnorderedCollection.lean). These bounded-pointer lemmas admit unreachable forward edges and cycles; their copied-root representation and peak capacity remain explicit. The broader finite-copy contract below removes these pointer/representation premises.

- [x] Remove global child liveness, heap ordering and tree representation from raw all18 GC certificates and recursive machine simulations — [RepairedRawCopySourceExecution](../wasm-interpreter-proof/SectorLispWasm/RepairedRawCopySourceExecution.lean), [RepairedRawFiniteCollectorSimulation](../wasm-interpreter-proof/SectorLispWasm/RepairedRawFiniteCollectorSimulation.lean), [RepairedRawEvaluationFiniteCollection](../wasm-interpreter-proof/SectorLispWasm/RepairedRawEvaluationFiniteCollection.lean). Exact finite source copy supplies all native15/native16 children, compaction encodings and full raw state; opaque old roots and unvisited dangling fields are admitted. Peak/fuel capacities and exact car-first source copy remain explicit; full source certificate existence, raw PRINT aliases and mixed-GC correspondence remain open.

- [x] Construct actual native16 from arbitrary finite original mixed-order GC,
  with the same allocation frontier, root identity, tick cost and compacted visited
  boundary shape — [RepairedRawMixedCollectorSimulation](../wasm-interpreter-proof/SectorLispWasm/RepairedRawMixedCollectorSimulation.lean).
  [RepairedRawMixedGcBoundary](../wasm-interpreter-proof/SectorLispWasm/RepairedRawMixedGcBoundary.lean)
  derives finite car-first copying from source destination freshness;
  [RepairedRawMixedGcPlacement](../wasm-interpreter-proof/SectorLispWasm/RepairedRawMixedGcPlacement.lean)
  and [RepairedRawMixedGcCompaction](../wasm-interpreter-proof/SectorLispWasm/RepairedRawMixedGcCompaction.lean)
  preserve exact old opaque identities and placed new nodes, without global child
  liveness or represented trees. Full actual raw state/I/O are constructed.
  Stored child layouts may differ; an identity-preserving heap relation and its
  recursive evaluator transport remain open. The full mixed-GC box stays unchecked.
  [Verify the boundary entries](../audit.md#wasm-mixed-gc-boundary-and-actual-collector-correspondence).

- [x] Derive actual disjoint node allocation plans and an explicit address bijection
  between arbitrary mixed-GC source collection and actual native16 —
  [RepairedRawMixedCollectorLayout](../wasm-interpreter-proof/SectorLispWasm/RepairedRawMixedCollectorLayout.lean),
  [RepairedRawGcAllocationLayout](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcAllocationLayout.lean)
  and [RepairedRawGcCompactedLayout](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcCompactedLayout.lean).
  [RepairedRawGcAddressPermutation](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcAddressPermutation.lean)
  proves both occurrence/address round-trips, inverse and bijectivity;
  [RepairedRawGcPointerPermutation](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcPointerPermutation.lean)
  preserves typed identity, EQ/ATOM and finite word encodings, fixing uncopied
  addresses. Equal-valued nodes stay distinct. Complete actual raw state/I/O
  are retained; new-region fields and fetches are proved below. Old-prefix/raw
  atomic fields and recursive evaluator transport remain open. This does not complete the full mixed-GC box.
  [Verify the identity entries](../audit.md#wasm-mixed-gc-allocation-plans-and-pointer-identity).

- [x] Derive two-sided CAR/CDR fetch correspondence for every collected new-region
  cell under the actual mixed-GC node bijection —
  [RepairedRawGcCanonicalFields](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcCanonicalFields.lean),
  [RepairedRawGcStoredFields](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcStoredFields.lean)
  and [RepairedRawGcFetchCorrespondence](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcFetchCorrespondence.lean).
  Canonical fields and their bounds are derived from actual disjoint layouts,
  rather than assumed as a heap relation. The actual native16 theorem in
  [RepairedRawMixedCollectorLayout](../wasm-interpreter-proof/SectorLispWasm/RepairedRawMixedCollectorLayout.lean)
  now carries this field relation and complete actual raw state/I/O.
  [RepairedRawGcOrderObservation](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcOrderObservation.lean)
  proves a finite non-closed source counterexample: two allowed orders leave an
  old field unchanged while its dereference observes different new atoms.
  It does not refute initialized reachability or closure-qualified theorems.
  Old-prefix closure/reachability, raw atomic fields and recursive transport
  remain open; the full mixed-GC box stays unchecked.
  [Verify these entries](../audit.md#wasm-mixed-gc-heap-fields-and-order-observations).

- [x] Derive global heap-field and recursive association-lookup correspondence
  between two actual original mixed-GC outcomes, with explicit source old-prefix
  closure — [RepairedRawGcHeapCorrespondence](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcHeapCorrespondence.lean)
  and [RepairedRawGcAssocCorrespondence](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcAssocCorrespondence.lean).
  Actual writes/compaction derive old-prefix agreement and final freshness;
  actual layouts derive the new-field relation. Typed lookup and duplicate-key
  precedence are transported in both directions. The native16 theorem in
  [RepairedRawMixedCollectorLayout](../wasm-interpreter-proof/SectorLispWasm/RepairedRawMixedCollectorLayout.lean)
  returns its actual heap as an admitted original HeapCollect outcome and
  supplies global field correspondence when closure is established.
  Closure at all reachable entries and raw atomic-field/full evaluator
  correspondence remain open; this conditional scope does not close the full box.
  [Verify these entries](../audit.md#wasm-mixed-gc-closed-prefix-lookup-and-recursive-frames).

- [x] Derive exact entry-prefix heap preservation through all18 raw source rules,
  including both GC orders and actual READ/PRINT —
  [RepairedRawHeapFrame](../wasm-interpreter-proof/SectorLispWasm/RepairedRawHeapFrame.lean)
  and [RepairedRawCallHeapFrame](../wasm-interpreter-proof/SectorLispWasm/RepairedRawCallHeapFrame.lean).
  No global closure, child-liveness or represented-tree premise is required.
  [RepairedRawConcreteHeapFrame](../wasm-interpreter-proof/SectorLispWasm/RepairedRawConcreteHeapFrame.lean)
  derives the same frames directly from finite carried-source Eval/Evlis/Evcon/Apply,
  without a cost/certificate or machine-run premise. An already discharged
  application-entry closure duty is retained by its two recursive calls up to
  outer GC. Prefix agreement alone does not establish closure at new call entries.
  [Verify these entries](../audit.md#wasm-mixed-gc-closed-prefix-lookup-and-recursive-frames).

- [x] Lift all18 original partial-field named source rules into the raw-record
  source semantics — [RepairedRecordRecursiveFieldLift](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordRecursiveFieldLift.lean).
  [RepairedRecordFieldLift](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordFieldLift.lean)
  proves actual fetch extension and READ/PRINT field-view parametricity;
  [RepairedRecordPrimitiveLift](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrimitiveLift.lean)
  retains original primitive metadata, carried records and literal PRINT aliases.
  Every source constructor retains exact heap, pointers, costs and ordered events,
  with both original GC orders. Initial partial-field coherence and stability of
  the same metadata predicate under atomic-view replacement are explicit duties;
  the actual carried metadata family proves stability. Arbitrary metadata stability,
  machine realization of all lifted outcomes and full alias behavior remain open.
  [Verify these entries](../audit.md#wasm-original-partial-field-source-and-raw-record-lifting).

PRINT now connects arbitrary original alias words to actual complete Apply19
execution with the common raw state, literal heap, unchanged memory and ordered
I/O — [RepairedRawPrintWordSimulation](../wasm-interpreter-proof/SectorLispWasm/RepairedRawPrintWordSimulation.lean).
Result width is derived from the original AX word; no whole-heap window or
result-fit premise is added. [RepairedRecordPrintWordSimulation](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordPrintWordSimulation.lean)
also connects original partial-field PRINT to this machine contract under the
same metadata-stability/coherence duties. Both construct the all18 PRINT source
certificate from initial resources. The decoded result is admitted by the same
original source primitive; it is not equated with every large typed alias.
Recursive alias/EQ/fetch and mixed-GC transport remain unchecked below.
[Verify the word and full-state entries](../audit.md#wasm-original-print-alias-words-and-raw-machine-execution).

[RepairedPrintAliasIdentity](../wasm-interpreter-proof/SectorLispWasm/RepairedPrintAliasIdentity.lean)
proves that all typed EQ probes survive AX decoding exactly when the original
alias is canonical. [RepairedPrintAliasObservation](../wasm-interpreter-proof/SectorLispWasm/RepairedPrintAliasObservation.lean)
constructs two actual finite original PRINT sources for EQ spelling: atom3584
and cell9088 share AX and source state/cost/events, while typed ATOM/EQ differ.
Complete native PRINT returns word3584 under the existing raw runtime contract;
complete native EQ also exposes the failure of word-only alias transport.
The source frontier exceeds 9088; initialized whole-program reachability
is not proved or refuted. Full recursive alias correspondence remains unchecked.
[Verify these identity and execution entries](../audit.md#wasm-print-alias-identity-and-native-observations).

- [x] Connect partial-field READ, the existing host-input reset and all18 named
  Eval to the raw-record source program boundary —
  [RepairedRecordParsedFieldLift](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordParsedFieldLift.lean).
  The exact heap, cache, world, records, frontier, pending byte, pointers, costs
  and events are retained while the partial atomic view is extended. No source
  certificate or machine run is supplied. The same metadata stability duty stays
  explicit; full machine/resource and successful/failure connections remain open.
  [Verify these entries](../audit.md#wasm-original-partial-field-source-and-raw-record-lifting).

## Completed failure-path foundation

- [x] Prove that a real pending abort4 has no Core step or normal host resumption, and that every continuation is empty — [HostFailure](../wasm-interpreter-proof/SectorLispWasm/HostFailure.lean).
- [x] Execute the decoded zero-condition require5 body and complete native call to abort4, retaining reason/detail and proving terminal behavior — [RequireFailure](../wasm-interpreter-proof/SectorLispWasm/RequireFailure.lean). [Verify both failure-path groups](../audit.md#wasm-abort-and-failed-require-execution).

- [x] Execute zero-fuel tick6 and full Eval22 before dispatch, preserving the complete store/caller/world; derive Eval22 failure from the actual restored initialized store — [TickFailure](../wasm-interpreter-proof/SectorLispWasm/TickFailure.lean) and [EntryFuelFailure.initialized_eval_zero_fuel](../wasm-interpreter-proof/SectorLispWasm/EntryFuelFailure.lean).
- [x] Execute invalid raw-pointer decoder8 rejection to abort4 with exact code6/raw-word detail — [DecodeFailure](../wasm-interpreter-proof/SectorLispWasm/DecodeFailure.lean). [Verify all new failure entries](../audit.md#wasm-zero-fuel-and-invalid-pointer-execution).

- [x] Construct the permitted failed memory.grow path through full ensure7, including page rounding and the current restored initialized one-page store; retain local2 = −1 and exact abort code18/end detail — [EnsureFailure](../wasm-interpreter-proof/SectorLispWasm/EnsureFailure.lean), [InitializedEnsureFailure](../wasm-interpreter-proof/SectorLispWasm/InitializedEnsureFailure.lean). [Verify the entries](../audit.md#wasm-memory-growth-failure-execution). The existing semantics also permits successful growth; this is not a determinism claim.

- [x] Extend the admitted typed host model with output/event appends before limit errors and ordered mutation failures retaining earlier writes; prove that every normal mutation/browser result is unchanged — [HostFaultModel](../wasm-interpreter-proof/SectorLispWasm/HostFaultModel.lean).
- [x] Construct actual import-call failed executions for output capacity, event capacity after a memory write, and later outside-heap/memory-bounds mutation failures; pending failures have no normal continuation — [HostFaultExecution](../wasm-interpreter-proof/SectorLispWasm/HostFaultExecution.lean). [Verify all entries](../audit.md#wasm-failed-host-observations). Four finite checks separately exercise the unchanged JavaScript import closures.

- [x] Construct full alloc12 heap-capacity failure after its actual tick and saved count, including the current restored initialized store with heap_limit0; prove exactly one fuel/step update and unchanged count/limit/whole memory — [AllocFailure](../wasm-interpreter-proof/SectorLispWasm/AllocFailure.lean), [InitializedAllocFailure](../wasm-interpreter-proof/SectorLispWasm/InitializedAllocFailure.lean). [Verify all entries](../audit.md#wasm-allocator-capacity-failure). A test-only export separately checks the unchanged internal alloc12 bytes.

- [x] Execute atomic field-span overflow through the actual addr9 branch/block/native call to abort4, before either field load; derive current restored initialized bindings and preserve store/caller/world — [AddrFailure](../wasm-interpreter-proof/SectorLispWasm/AddrFailure.lean), [InitializedAddrFailure](../wasm-interpreter-proof/SectorLispWasm/InitializedAddrFailure.lean). [Verify the entries](../audit.md#wasm-atomic-address-failure).

- [x] Preserve accumulated host faults through actual suffix/label/native contexts and successful prefixes; construct complete emit23/24 output/event-limit paths with retained byte/event/hit observations and initialized bindings — [HostFaultContext](../wasm-interpreter-proof/SectorLispWasm/HostFaultContext.lean), [EmitFailure](../wasm-interpreter-proof/SectorLispWasm/EmitFailure.lean), [InitializedEmitFailure](../wasm-interpreter-proof/SectorLispWasm/InitializedEmitFailure.lean). [Verify these entries](../audit.md#wasm-accumulated-host-failure-execution). Full READ/Eval/Apply/GC/PRINT failure integration remains below.

- [x] Construct complete put32→emit24→emit23→event2 mutation/limit failure, retaining earlier byte/hit/write/event observations and suspended LF/register/caller suffixes; derive initialized put32 limit bindings and prove explicit live-heap/count bounds — [PrintMutationFailure](../wasm-interpreter-proof/SectorLispWasm/PrintMutationFailure.lean), [InitializedPutFailure](../wasm-interpreter-proof/SectorLispWasm/InitializedPutFailure.lean), [HostMutationBounds](../wasm-interpreter-proof/SectorLispWasm/HostMutationBounds.lean). [Verify these entries](../audit.md#wasm-print-mutation-failure-execution). The outside-memory case is excluded under full live-heap capacity; [HostMutationsMemorySafety](../wasm-interpreter-proof/SectorLispWasm/HostMutationsMemorySafety.lean) excludes that memory fault for arbitrary ordered mutation lists under initial full live-heap capacity; interpreter-wide invariant preservation and recursive callers remain open.

- [x] Construct full recursive native33 fuel exhaustion for arbitrary finite stored non-NUL names, retaining exact prefix output/events/hits and tick/store updates; derive all twelve actual initialized builtin-name bindings and memory — [NameFuelFailure](../wasm-interpreter-proof/SectorLispWasm/NameFuelFailure.lean), [InitializedNameFuelFailure](../wasm-interpreter-proof/SectorLispWasm/InitializedNameFuelFailure.lean). [Verify the entries](../audit.md#wasm-recursive-name-failure-execution). Initial name span, fuel and host capacities/no mutations are explicit; other recursive callers and competing host failures remain open.

- [x] Construct complete object34 atom fuel exhaustion and initialized builtin cases, then propagate atomic-head fuel failure through full list35 and object34 cell callers; retain actual ticks, marker/name output, events and suspended arbitrary tails — [ObjectAtomFuelFailure](../wasm-interpreter-proof/SectorLispWasm/ObjectAtomFuelFailure.lean), [InitializedObjectFuelFailure](../wasm-interpreter-proof/SectorLispWasm/InitializedObjectFuelFailure.lean), [ListNativeFuelFailure](../wasm-interpreter-proof/SectorLispWasm/ListNativeFuelFailure.lean) and [ObjectCellFuelFailure](../wasm-interpreter-proof/SectorLispWasm/ObjectCellFuelFailure.lean). [Verify the entries](../audit.md#wasm-recursive-object-and-list-fuel-failure). Initial heap/name spans, fuel and host capacities/no mutations are explicit; arbitrary nested heads, later successful-tail prefixes and competing host failures remain open.

## Remaining full-scope requirements

The [expanded acceptance register](../docs/wasm-expanded-gates.md) preserves all34
leaf requirements with stable IDs, explicit dependencies and acceptance artifacts.
The count includes5 overlapping parent duties and11 original child duties;
50 open tree boxes are not50 independent tasks. No requirement is closed by
this expansion. Existing prerequisite evidence remains separately recorded.

Successful correctness is being pursued under the owner's accepted non-exhaustion assumption. The failure-path entries below record additional coverage; successful correctness still requires the full intended source correspondence and host contract. A child is complete only when its linked source establishes the stated connection.

- [ ] Connect every interpreter failure trigger to actual execution.
  - [ ] Propagate fuel exhaustion reached after successful recursive calls, retaining their earlier state/I/O changes — entry failure is already proved in [EntryFuelFailure](../wasm-interpreter-proof/SectorLispWasm/EntryFuelFailure.lean); native33, object34 atoms and list35/object34 atomic-head paths are now proved above; the original nonempty READ/Eval22/application20/GC path and its enclosing Evlis17 head are now constructed below; arbitrary other nested/list-tail and remaining failure paths stay open.
    - [ ] Enumerate the remaining recursive-call/list-tail fuel-failure sites against actual native bodies; distinguish already verified paths from still uncovered callers.
    - [ ] Construct the remaining post-recursion exhaustion executions through the enclosing native calls, including their exact guards, local returns and abort state.
    - [ ] Prove that every constructed exhaustion path retains all earlier successful store, output, event and write changes, with no synthetic normal resumption.
  - [x] Execute intern28 atom-limit and fixed32768 rejections through the whole repaired search/new-entry call — [InternCapacityFailure](../wasm-interpreter-proof/SectorLispWasm/InternCapacityFailure.lean), [InternCreationFailure](../wasm-interpreter-proof/SectorLispWasm/InternCreationFailure.lean), [RepairedInternFailure](../wasm-interpreter-proof/SectorLispWasm/RepairedInternFailure.lean). Both ordered searches, genuine original-name miss, hit33, end-local assignments, conjunction and native require5 reach exact abort4 reason3/detail0. Only the length cache changes; whole memory/frontier, caller and hit world are retained, with no normal resumption. Representation, finite token bounds and concrete bindings are explicit. [Verify all entries](../audit.md#wasm-complete-intern28-capacity-failure). Higher READ/Eval failure callers remain below.
  - [x] Complete cell-count/address and loaded-field decoder failures through addr9/car10/cdr11 — [AddrFieldFailure](../wasm-interpreter-proof/SectorLispWasm/AddrFieldFailure.lean), [AddrCountFailure](../wasm-interpreter-proof/SectorLispWasm/AddrCountFailure.lean), [FieldFailureCalls](../wasm-interpreter-proof/SectorLispWasm/FieldFailureCalls.lean). Full calls retain atom-span, first/second atomic-halfword, unaligned input and unsigned count rejection, exact abort4 reason/detail, complete store/caller/world and no normal resumption. [FieldFailureConditions](../wasm-interpreter-proof/SectorLispWasm/FieldFailureConditions.lean) covers every raw aligned non-atom word and invalid finite atomic field pair; [InitializedFieldFailure](../wasm-interpreter-proof/SectorLispWasm/InitializedFieldFailure.lean) derives current shipped bindings and zero-count/unaligned cases. Memory/load bounds are explicit. Cell CAR/CDR word-loads have no decoder8 call. [Verify all entries](../audit.md#wasm-complete-address-and-field-failure-calls). Higher Eval/Apply and accumulated host-failure callers remain below.
  - [ ] Connect remaining reader/input, association/binding/parameter, evaluator/condition and GC/PRINT guards to their actual native callers — [IoBody](../wasm-interpreter-proof/SectorLispWasm/IoBody.lean), [BindingBody](../wasm-interpreter-proof/SectorLispWasm/BindingBody.lean), [EvalBody](../wasm-interpreter-proof/SectorLispWasm/EvalBody.lean), [CopyBody](../wasm-interpreter-proof/SectorLispWasm/CopyBody.lean), [PrintBody](../wasm-interpreter-proof/SectorLispWasm/PrintBody.lean).
    - [ ] Connect remaining reader/input guards through their complete READ native callers, preserving exact reason/detail and the preceding state.
    - [ ] Connect remaining association, binding and parameter guards through complete actual callers rather than stopping at isolated guard bodies.
    - [ ] Connect remaining evaluator and condition guards through their recursive native caller contexts.
    - [ ] Connect remaining GC guards through copy/collect and their actual enclosing callers, including previously successful recursive work.
    - [ ] Connect remaining PRINT guards through recursive object/name/list native callers; retain exact prior output and failure state.
- [ ] Connect the final full-interpreter failure theorem to verified host observations across accumulated effects.
  - [ ] Carry failed imports through the full READ31 and recursive Eval/Evlis/Evcon/Apply paths, retaining every earlier successful prefix — [HostFaultContext](../wasm-interpreter-proof/SectorLispWasm/HostFaultContext.lean) supplies composition rules; concrete whole-interpreter paths remain open.
    - [ ] Carry each remaining failed import through the complete READ31 call, retaining its successful earlier scan/read/host prefix.
    - [ ] Carry failed imports through each remaining recursive Eval/Evlis/Evcon/Apply caller edge and return context.
    - [ ] Combine those complete caller executions with exact accumulated store/output/events/writes and the admitted host-failure observation.
  - [ ] Connect remaining PRINT and GC callers, including ordered mutation failures after earlier writes — [HostFaultExecution](../wasm-interpreter-proof/SectorLispWasm/HostFaultExecution.lean), [PrintBody](../wasm-interpreter-proof/SectorLispWasm/PrintBody.lean), [CollectBody](../wasm-interpreter-proof/SectorLispWasm/CollectBody.lean). Native23/24 and put32 limit/mutation paths are proved above; remaining recursive PRINT/name/list and GC connections stay unchecked.
    - [ ] Complete remaining recursive PRINT/name/list host-failure caller executions, including ordered mutation failures after earlier writes.
    - [ ] Complete remaining GC and enclosing caller host-failure executions, retaining all earlier copy/collect work and mutation effects.
  - [ ] Discharge the admitted host contract's count bounds and all allowed mutation cases at the actual interpreter boundary; retain exact output/event/write state without synthetic normal resumption — [HostFaultModel](../wasm-interpreter-proof/SectorLispWasm/HostFaultModel.lean). Generic unsigned count modeling alone does not discharge the JavaScript signed-count connection.
    - [x] Extract correlated native entry/address and frame/code evolution histories for every active child local frame; derive actual count-writing owner/PC12 or16 rather than merely inspecting the closure table.
    - [ ] Derive application20 local3's saved pre-Evlis count and its bounds through nested Evlis/Apply/GC, using the actual collect16 caller and return contexts.
    - [ ] Prove alloc12 count/frontier bounds at every actual prefix, including guard/ensure/write failures and both memory.grow alternatives.
    - [ ] Prove copy15/collect16 active mark/base/next/scratch bounds and count replacements at every actual prefix, including recursion, early return and failures.
    - [ ] Combine initialization, both count writers and host global frames into count≤accepted limit≤1m at every real interpreter prefix, then derive the JavaScript signed-count connection.
    - [ ] Discharge every admitted ordered mutation/limit outcome at the actual interpreter boundary and retain exact output/events/writes on failure without normal resumption.
- [ ] Complete raw-field behavior and correspondence to the intended original Sector Lisp specification.
  - [ ] Connect corrected READ field updates and carried records to the required original metadata scope — [RepairedReadFieldSemantics](../wasm-interpreter-proof/SectorLispWasm/RepairedReadFieldSemantics.lean), [RepairedRecordConcreteSource](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordConcreteSource.lean). Do not equate arbitrary older metadata witnesses without a proof.
    - [ ] Prove the required connection from corrected READ field updates and carried records to the actual original metadata witnesses; document unsupported equality claims.
    - [ ] Propagate that original metadata relation through the required READ/Eval/Apply callers without replacing arbitrary original witnesses by canonical ones.
  - [ ] Complete raw PRINT word and large-heap alias behavior in the final source correspondence — [RepairedPrintWordDecode](../wasm-interpreter-proof/SectorLispWasm/RepairedPrintWordDecode.lean). Canonical decoded results alone do not establish arbitrary raw-pointer equality.
    - [ ] Cover allowed raw PRINT words and large-heap aliases against actual decoder/native PRINT behavior, including noncanonical pointer cases.
    - [ ] Prove the claimed original output/result correspondence over that full raw-pointer scope; preserve any source gap instead of inferring arbitrary equality from canonical results.
  - [ ] Connect allowed mixed-GC outcomes and older source metadata through shared invariants and all recursive callers — [RepairedRecordCertifiedMutualSimulation](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordCertifiedMutualSimulation.lean). The finite carried-source simulation does not establish this broader connection.
    - [ ] Establish shared state/metadata invariants for every allowed mixed-GC outcome, retaining the original older-metadata scope.
    - [ ] Propagate those invariants through all required recursive source/machine callers, not only the finite carried-source simulation.
- [ ] Assemble and verify the final successful-correctness theorem for the full intended specification under non-exhaustion.
  - [ ] Construct the full source/machine successful connection for all18 cases, including the preceding raw-field and resource obligations — [RepairedRecordSourceProgram](../wasm-interpreter-proof/SectorLispWasm/RepairedRecordSourceProgram.lean) is the existing finite successful main, not the final full-scope theorem.
    - [ ] Construct the full original all18 source/machine successful connection after the raw-field, metadata, mixed-GC and resource gates are discharged.
    - [ ] Compose all branches and recursive callers into the intended full non-exhaustion program theorem, with complete state and ordered observations.
  - [ ] Tie that theorem to the same shipped binary, actual initialization and admitted host contract, with complete state and ordered observations — [RepairedWholeModule](../wasm-interpreter-proof/SectorLispWasm/RepairedWholeModule.lean), [RepairedBrowserWarmup](../wasm-interpreter-proof/SectorLispWasm/RepairedBrowserWarmup.lean).
    - [ ] Tie the full theorem to the same shipped binary and actual initialized/restored store; derive its required bindings and initial invariants.
    - [ ] Instantiate the admitted host contract and complete ordered observations at that actual boundary rather than assuming an unrelated host or store.
  - [ ] Check the final theorem's actual assumptions and declaration against the complete claimed successful scope, and publish its reproducible entry in [audit.md](../audit.md). Complete successful interpreter correctness remains open until the source correspondence, initialization and host requirements are discharged.
    - [ ] Read the final declaration and compare each actual hypothesis/conclusion with all original successful-scope requirements; retain unsupported or narrower claims as open.
    - [ ] Verify the final root and axiom audit and publish a reproducible full-theorem entry in audit.md; keep Lean verification, public delivery and upstream acceptance distinct.

The [initialized PRINT experiment](../docs/wasm-initialized-print-alias.md) reaches frontier10007 through actual native READ, using untouched default limits and the exact shipped image. Its nine observed shell cells satisfy [RepairedPrintAliasObservedShell](../wasm-interpreter-proof/SectorLispWasm/RepairedPrintAliasObservedShell.lean): ORIGINAL Eval admits NIL after PRINT selects cell9088, whereas the actual runtime returns T, both with20 evaluator steps and EQ output. The [original initialized source READ](../wasm-interpreter-proof/SectorLispWasm/RepairedPrintAliasReadAssembly.lean) now derives that complete shell from the exact input and admits the NIL branch. The concrete initialized native execution is supplied below. The required full correspondence remains open; a differing admitted source branch alone does not establish a counterexample for every refinement direction.

The [original reader mirror](../wasm-interpreter-proof/SectorLispWasm/RepairedOriginalReadCompute.lean) now constructs ORIGINAL ReadCost/Object/List derivations from computational success, with full states and arbitrary frozen atomic fields. The old monolithic computational certificate remains unverified; the exact initialized source READ is proved by structural composition below. The [partial-field GC connection](../wasm-interpreter-proof/SectorLispWasm/RepairedOriginalSourceGcThenEq.lean) derives selected old/outside duties from actual original partial fetches, lifts all18 record-named children and constructs the actual native16/drop/EQ sequence. Record-named READ uses corrected fields; this does not identify it with frozen original READ or complete original metadata/PRINT/host scope.

The [input certificate](../wasm-interpreter-proof/SectorLispWasm/RepairedPrintAliasInput.lean) proves the complete5000-leaf input has20032 ASCII BIOS keys by structural induction. [Original word scanning](../wasm-interpreter-proof/SectorLispWasm/RepairedOriginalReadWords.lean) constructs original word READs from actual queues; [source composition](../wasm-interpreter-proof/SectorLispWasm/RepairedOriginalReadCompose.lean) joins whitespace prefixes, list heads/tails and closing delimiters with exact source ticks, states and ordered events. These lemmas are used by the complete original initialized READ certificate below; the full initialized source/machine connection remains open. [Verify entries](../audit.md#original-read-composition).

The [original structural tree READ](../wasm-interpreter-proof/SectorLispWasm/RepairedOriginalReadTree.lean) now constructs original buffered and whitespace-entry derivations for every supported positive leaf count, with exact root, frontier, source ticks, delimiter and arbitrary BIOS tail. Its complete5000-leaf payload has54991 buffered ticks, root cell(start+9997) and frontier start+9998. The strengthened certificates retain the exact single-intern A name table/frontier. The original initialized READ below assembles the outer ATOM/PRINT/QUOTE shell and concrete final names/fields; the concrete initialized native execution is supplied below, while full original correspondence remains open. [Verify entries](../audit.md#original-balanced-tree-read).

The [complete original initialized READ](../wasm-interpreter-proof/SectorLispWasm/RepairedPrintAliasReadAssembly.lean) is now constructed from the exact20032-key source, with rootcell10006, cost55057, frontier10007, records+A478/finish480, empty remaining input, nine shell fields and heap freshness. After the actual parse boundary, the original evaluator admits NIL at20 ticks and two ordered events. The shipped-WASM T result remains separate completed runtime evidence. A differing admitted source branch alone does not disprove every refinement direction; the concrete initialized native execution is supplied below, while the required full original correspondence/metadata/mixed-GC/host scope remains open. [Verify entries](../audit.md#original-initialized-read-and-nil-branch).

The [original READ atomic-field frame](../wasm-interpreter-proof/SectorLispWasm/RepairedReadAtomicFrame.lean) transports the original reader-only derivation without equating original and raw evaluator maps. The [initialized native warmup/READ certificate](../wasm-interpreter-proof/SectorLispWasm/RepairedOriginalInitializedNativeRead.lean) discharges every scalar READ duty under default limits, then constructs actual run36 and native31 with the exact fuel/steps/rules restoration. It retains the full returned raw evaluator state, rootcell10006, frontier10007, records+A478/finish480, fuel944943/steps55057, memory growth and ordered input/output. Caller instance equality and admitted host bindings remain explicit. The subsequent concrete Eval22 execution is supplied below; full intended original correspondence/metadata/mixed-GC/host/successfailure scope remains open. [Verify entries](../audit.md#original-initialized-native-warmup-and-read).

The [initialized native PRINT/ATOM certificate](../wasm-interpreter-proof/SectorLispWasm/RepairedInitializedPrintAliasEval.lean) now constructs actual run36/native31/native22 calls for the complete5000-leaf original input under unchanged defaults, with exact host restoration and parse boundaries. Its source certificate derives temporary allocations and stopped copies within peak10009/480, returns T at20 ticks, emits EQ, and restores the exact parsed heap. The full raw final state has fuel944923/steps55077; parser and evaluator observations remain separate. No post-READ heap, evaluator certificate or successful future run is a premise. This concrete initialized execution retains the original NIL alias separately; full original metadata/arbitraryPRINTaliases/both mixed-GC orders/admittedhost/successfailure correspondence remains open. [Verify entries](../audit.md#initialized-native-print-alias-evaluator).

The [raw GC halfword boundary](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcHalfwordBoundary.lean) gives exact typed oldness conditions at every mark, and derives all atomic pointers old at actual mark≥8192 from unsigned loads plus actual field coherence. All18 raw named Eval retains this large-frontier region, arbitrary original PRINT aliases and both mixed-GC orders. The [actual halfword continuations](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcHalfwordContinuation.lean) derive selected duties from the inherited common raw runtime for full EQ, CAR/CDR and CONS. Original READ and all18 source children also construct native16/drop/EQ with that atomic duty discharged from the actual GC-entry state. Names, related typed results, full state, two-sided post-allocation heap fields, memory growth and ordered effects are retained. Target runtime/old-prefix closure/physical resources remain explicit in primitive entries; the READ caller derives closure and collection order. Smaller marks and full original metadata/arbitraryalias/recursive/admittedhost/successfailure correspondence remain open. [Verify boundary](../audit.md#raw-gc-halfword-oldness-boundary) and [actual continuations](../audit.md#actual-mixed-gc-continuation-above-the-halfword-bound).

The [defined-field recursive lift](../wasm-interpreter-proof/SectorLispWasm/RepairedPartialFieldLift.lean) now transports all18 record-named constructors with a possibly proper subset of raw fields, including a frozen initial source domain. The same actual reader/evaluator memory derives entry inclusion without global refreshed-map equality; the complete original frozen initial domain is now derived directly from actual initialized memory. The [partial-field GC continuation](../wasm-interpreter-proof/SectorLispWasm/RepairedPartialFieldGcContinuation.lean) proves atom-only fields after every finite original initialized READ and through all18 record-named children, then constructs actual native16/drop/EQ with selected atomic duties derived at every mark. Every original PRINT alias and both mixed GC orders remain allowed. Record-named READ still uses corrected partial-field refresh; arbitrary original metadata annotation, actual child-to-GC-entry representation/resources and full host/successfailure correspondence remain open. [Verify recursive lifting](../audit.md#partial-field-recursive-lifting) and [GC continuation](../audit.md#partial-field-gc-and-actual-continuation).

The [original native READ field boundary](../wasm-interpreter-proof/SectorLispWasm/RepairedOriginalReadBoundary.lean) constructs actual warmup36/native31 for every admitted browser option and every finite original initialized READ. The original derivation supplies its own source-only cost; ordinary source-size/fuel/host duties remain explicit. The same actual native31 result retains full state, the frozen source field map, names, bytes frame, growth and ordered I/O, and derives entry inclusion/atom-only fields for all18 record-named source lifting. Exact host fuel/steps restoration and rules reset separate the warmup and READ calls. The subsequent source lift retains all original PRINT aliases and both mixed-GC orders; native22 execution, arbitrary original metadata annotation and full failure/host coverage remain open. [Verify entries](../audit.md#original-native-read-field-boundary).

The [original mixed-GC PRINT transport](../wasm-interpreter-proof/SectorLispWasm/RepairedMixedGcPrintTransport.lean) preserves every finite atom/name/proper/dotted PRINT derivation, exact raw registers, costs and ordered output across genuine original mixed-GC heaps. Old-prefix closure derives heap correspondence; an old environment permits its relocation, while a separate entry keeps arbitrary incoming DX unchanged. Every chosen original returned alias remains allowed unchanged. At the same return registers, the relocated alias is allowed exactly when its original sixteen-bit encoding agrees; liveness follows from the common frontier without a global8192-cell restriction. Encoding agreement does not assert typed identity. This is complete original PRINT source transport, not a claim of native34/35, arbitrary metadata annotation or full recursive source/machine coupling. [Verify entries](../audit.md#original-print-across-mixed-gc).

The [actual GC→PRINT continuation](../wasm-interpreter-proof/SectorLispWasm/RepairedRawGcThenPrint.lean) now constructs native16/drop/Apply19 PRINT after either original mixed-GC outcome, using the same returned memory/runtime and deriving PRINT host duties from the collector's exact effects. The machine returns the zero-extended original AX; both the chosen original alias and canonical decoded pointer remain source outcomes. Full state, literal post-PRINT heap, memory growth and ordered effects are retained without a PrintResultFits/global heap window or future target-state/run premise. GC-entry runtime, finite copy/fuel/peak/host room, old-prefix closure, old environment and the single selected fetch duty remain explicit. This connects the original recursive PRINT transport above to actual execution; full all18/source/metadata/host/successfailure correspondence remains open. [Verify entry](../audit.md#actual-gc-and-original-print-continuation).

The [original READ/application-child GC→PRINT bridge](../wasm-interpreter-proof/SectorLispWasm/RepairedReadChildrenGcThenPrint.lean) derives GC order and old-prefix closure from original READ and every named application child. Defined-field inclusion and atom-only fields derive the selected raw fetch/atomic duty at any mark; the same completed original native31 return supplies both entry invariants. Finite PRINT is independent of the atomic-field view and retains every chosen alias, raw register, cost and ordered event. The resulting actual native16/drop/Apply19 run retains exact AX and full state/effects without a result-fit/global heap window or target-run premise. Metadata stability, old environment and actual GC-entry runtime/resources remain explicit. The intervening all18 source children are lifted; this is not a claim that their full native22 runs, arbitrary metadata or host/failure recursion are proved. [Verify entries](../audit.md#original-read-and-application-children-to-gc-print).

The [actual mixed-GC application/ordinary Eval path](../wasm-interpreter-proof/SectorLispWasm/RepairedRawMixedApplication.lean) now constructs application20 and full ordinary Eval22/native21/application20/collect16 with the real caller return for any original mixed-GC outcome. It derives equal cost, common frontier and exact root/two-sided field correspondence to the native heap; it does not assume the source outcome has car-first physical identity. The actual full raw state, fuel/steps, memory growth and ordered observations come from the common simulation contract. Two same-contract Evlis/Apply child IHs, old-prefix closure, finite copy and peak capacity remain explicit; there is no collector IH or future-run/state premise. The existing exact certificate is constructed internally for the native outcome, while the original outcome remains arbitrary. Integrating this different-heap result through all18 recursive IHs, arbitrary original metadata and PRINT/host scope remains open. [Verify entries](../audit.md#actual-application-and-ordinary-eval-with-mixed-gc).

The [original initialized PRINT certificate obstruction](../wasm-interpreter-proof/SectorLispWasm/RepairedOriginalCertificateGap.lean) formally proves that the existing exact all18 certificate is not complete for the original allowed PRINT relation. The complete original initialized READ of the existing5000-leaf input supplies a PRINT admitting both atom3584 and cell9088 at the same state, cost and ordered events. Ample ordinary capacities certify the atom branch; no capacity can certify the cell alias in this scheme, because its PRINT constructor requires PrintResultFits. Thus universal exact-certificate existence is false, rather than merely awaiting a larger capacity proof. The full original specification remains unchanged, and this does not assert a runtime counterexample for every refinement direction. A full all18 source/machine proof must respect the intended quantifiers and original allowed outcome set; the canonical/car-first interface cannot replace that scope. [Verify entries](../audit.md#original-initialized-print-and-exact-certificate-incompleteness).

The [recursive heap pairing after mixed GC](../wasm-interpreter-proof/SectorLispWasm/RepairedHeapPairing.lean) retains a nontrivial bijection of existing cells while fixing every future allocation address at the common frontier. It composes successive pairings and transports exact selected heap fetches, both next-address writes, all finite association lookups and complete parameter-binding derivations, including cost, returned environment and final heap pairing. The actual mixed-GC root/field match supplies this relation directly. Preserved old-prefix cuts carry source closure to the paired heap, including a saved caller mark below the current allocation frontier when its cut is retained explicitly. This provides source-heap transport for resolve/anonymous Apply and allocation paths; it is not a full all18 machine induction or an assertion that arbitrary original PRINT aliases have identical typed results. Original metadata, the intended refinement quantifiers and full host/successfailure scope remain open. [Verify entries](../audit.md#recursive-heap-pairing-after-mixed-gc).

The [paired logical and executable copy proofs](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedLogicalCopy.lean) transport arbitrary finite original logical copies in both recursive orders over paired immutable sources and paired destination heaps, retaining exact cost, complete final heap pairing and mapped roots. The uncosted original derivation supplies its own cost certificate. Actual successful executable copy also transports with the same recursion fuel, including its actual absence/freshness guards and both recursive calls. The saved mark cut is explicit and may precede the current destination frontier. Compaction, the full all18 machine induction, original metadata, refinement quantifiers and host/successfailure scope remain open. [Verify entries](../audit.md#paired-original-logical-and-executable-copy).

The [paired compaction and finite native collection proofs](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedCompaction.lean) preserve the old cell permutation and fix the compacted suffix through a complete bijection. Actual allocation layouts derive the old-or-copied bounds for every copied field and root. All finite original collections, costed or uncosted, transport paired source heaps through both traversal orders and real compaction with exact cost/frontier, full heap pairing and mapped roots. With source freshness and old-prefix closure, every such collection constructs a finite actual native car-first copy over the paired source heap; compaction and the actual layout permutation compose into its complete heap/root correspondence without a target copy/run premise. Full all18 machine recursion, original metadata, PRINT refinement quantifiers and host/successfailure scope remain open. [Verify entries](../audit.md#paired-compaction-and-finite-native-collection).

The [paired native collector and complete caller proofs](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedNativeCollector.lean) derive freshness from actual raw memory and construct native16 from every original finite mixed collection over a paired source heap, with no target copy/run/result premise. Complete application20 and ordinary Eval22/native21 wrappers include both existing same-contract children, the collector and actual caller returns. They retain complete original post-GC heap/root pairing alongside actual BrowserRun, raw state, exact fuel/steps, memory growth, ordered effects and remaining input. Saved-mark cut/old closure, mapped input encoding and original scratch peak capacity remain explicit; the final compacted ceiling is not treated as peak capacity. General all18 integration of the existing exact child contracts, original metadata, PRINT refinement quantifiers and full host/successfailure scope remain open. [Verify entries](../audit.md#paired-native-collection-and-complete-caller-returns).

The [paired original fields and actual base branches](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPrimitives.lean) retain the original partial atomic domain through inclusion and atom-only shape, with no equality to the complete raw field map. Every selected heap/atomic fetch transports to the actual raw state. Original finite symbol lookup, QUOTE and ATOM/EQ/CAR/CDR/CONS construct complete paired-heap native calls under the common raw-state/resource/observation contract with mapped returns and exact costs. CONS also extends the complete heap pairing through both actual future-address allocations. This connects original frozen fields and source heap permutations to base branches; general all18 child induction, original PRINT aliases/metadata and full host/successfailure scope remain open. [Verify entries](../audit.md#paired-original-fields-and-actual-base-branches).

The [saved-map continuity proofs](../wasm-interpreter-proof/SectorLispWasm/RepairedSavedPairing.lean) retain the incoming address map below the saved mark through finite original mixed collection and complete native16, alongside the full actual BrowserRun/raw state/fuel/steps/growth/effects/input and original heap/root pairing. The actual traversal-layout bijection fixes old addresses; continuity composes and preserves the saved cut. Current fetch and association lookup can consume pointers encoded before the child, while refetched fields use the current map. Evlis allocation combines an earlier saved head with the current tail, and anonymous Apply binding consumes saved parameters/environment with current arguments, retaining exact cost and full final heap/root pairing. General all18 child-contract integration, original PRINT aliases/metadata and full host/successfailure scope remain open. [Verify entries](../audit.md#saved-map-continuity-across-native-collection).

The [shared heap-relating child contract](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedEvaluationSimulation.lean) returns each actual child state and updated heap map together with full raw execution, original partial atomic fields, equal source cache/world, and saved entry-map continuity. [Evlis composition](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedEvlis.lean) consumes two such uniform IHs, retaining tail/environment saved before head Eval and the head saved before tail Evlis. It constructs actual native17, allocation and the complete caller return with mapped root, exact fuel/steps, full state, memory growth and ordered I/O/input. Its [operational composition](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedEvlisNative.lean) requires no typed target Eval/Evlis derivations or allocation-run oracle. Source trace, old pointers/frontier and allocation ceiling remain explicit. This is a conditional induction step; full all18 source duties, original PRINT refinement quantifiers/metadata and host/successfailure scope remain open. [Verify entries](../audit.md#heap-relating-evlis-child-composition).

The [paired Resolve caller](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedResolve.lean) transports original finite association lookup to the actual heap and consumes the same heap-relating Apply child through native19 and full caller return. The [paired Evcon predicate](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedEvcon.lean) uses initial mapped entry fields and CURRENT post-child fields through the saved clauses pointer, constructing guardless18, actual refetch and all later-child resources. [Selected and skipped callers](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedEvconCases.lean) consume two same-contract IHs through current body/tail, hit7/hit8, Eval22/recursive18 and complete early returns; the saved environment and final map continuity retain full heap pairing/state/counters/growth/ordered I/O/input. The [outer conditional](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedConditional.lean) constructs mapped COND node lookup, native22/tick/native21/dynamic increment/COND18 and both caller returns. Source trace/current fetch/old-pointer/frontier and original metadata/capacity duties remain explicit. Full all18 mutual correctness, original PRINT refinement quantifiers and admitted host/successfailure scope remain open. [Verify entries](../audit.md#paired-resolve-and-conditional-callers).

The [paired induction bases](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedBaseCases.lean) now discharge the SAME general child contract directly for native22/native17 NIL, finite symbol lookup, QUOTE and ATOM/EQ/CAR/CDR/CONS. These nine base cases have no recursive IH; CONS also retains complete output heap/root pairing through actual allocation. The [paired collection result](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedCollectionResult.lean) constructs native16 from every original finite mixed collection while composing incoming and outgoing maps below the saved PARENT mark. The [general application](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedApplication.lean) uses two same-contract children and that actual collector to construct complete20/caller return, retaining pre-Evlis function/environment, current actual child states, full final pairing/map/counters/growth/ordered I/O/input. The [ordinary wrapper](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedOrdinary.lean) constructs mapped Eval22/native21/dynamic increment and both caller returns. Source old-pointer/frontier/closure/peak/trace duties, anonymous Apply, READ/PRINT metadata/refinement direction and full admitted host/successfailure remain open; the full all18 and program checkboxes therefore remain unchecked. [Verify entries](../audit.md#paired-induction-bases-and-collected-application).

The [paired anonymous Apply](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedAnonymous.lean) now transports original finite Pairlis, constructs all actual binding allocations and CURRENT body fetches, and consumes the SAME general paired Eval child contract to obtain complete native19/caller return with saved parent mapping. Source filled-heap/liveness duties derive actual environment encoding; allocation count derives source frontier growth. The [paired reader](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedRead.lean) discharges all five mutual parser constructors and constructs paired Read/Object/List costs with exact BIOS events, names, mapped results and full output heaps, without recursive IH premises. It feeds [actual native31](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedReadValue.lean) and [complete READ Apply19](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedApplyRead.lean), retaining the pending reset, both returns, full raw state/counters/growth and ordered observations. Original partial atomic fields remain unchanged; actual final fields derive from raw decoder coherence. Full source validity/capacity/metadata inclusion, all18 induction, PRINT aliases/refinement direction and admitted host/successfailure remain open; no whole-program checkbox is closed by these conditional results. [Verify entries](../audit.md#paired-anonymous-apply-and-read).

The [original named READ bridge](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedNamedRead.lean) now constructs complete Apply19/native31 as the SAME general paired Eval result from the original metadata witness. Exact paired records derive inclusion and atom-only shape of the original refreshed fields; they are kept distinct from the actual raw decoder view. There is no child IH, metadata-stability, target-run or future-state premise in that READ case. The [source invariant branches](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedSourceBranches.lean) use original all18 heap preservation and exact source I/O to derive saved pointers, source frontiers/traces and current old-prefix closure for Evlis, selected/skipped Evcon and application20/native16. The [complete ordinary caller](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedSourceOrdinary.lean) adds Eval22/native21 and all returns, consuming only the two SAME general Evlis/Apply children. Both original mixed GC choices remain allowed; no original GC-identity compatibility is assumed. Source validity/initial environment liveness and scalar/peak capacities, full mutual induction, arbitrary original metadata annotation/PRINT refinement and admitted host/successfailure remain open; these proofs do not close the whole-program checkboxes. [Verify entries](../audit.md#paired-original-read-and-source-invariants).

The [frozen original READ](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedFrozenRead.lean) also constructs the SAME general paired Eval result with full actual Apply19/native31, keeping its original metadata witness and unchanged atomic map. [Pure parser byte-prefix proofs](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedFrozenFields.lean) derive final inclusion below the entry frontier; [all18 frozen-domain preservation](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedFrozenDomain.lean) carries the protected domain from initialization through every original branch, both mixed GC orders and every PRINT alias. The [original mixed heap invariants](../wasm-interpreter-proof/SectorLispWasm/RepairedOriginalMixedHeapInvariant.lean) prove heap validity, result liveness, invocation frontier/old prefix and exact unchanged atomic map for all18 ORIGINAL frozen source branches. They discharge saved pointers/frontiers/traces/closure in [original Evlis/Evcon/application](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedOriginalSourceBranches.lean) and [complete ordinary callers](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedOriginalSourceOrdinary.lean), with full pairing/map/raw state/resources/ordered observations. Source peak/scalar bounds, full mutual construction, arbitrary original annotation/PRINT refinement and admitted host/successfailure stay open; no corrected READ or car-first identity source is substituted and whole-program checkboxes remain unchecked. [Verify entries](../audit.md#frozen-original-read-and-mixed-source-invariants).

The [original source heap bounds](../wasm-interpreter-proof/SectorLispWasm/RepairedOriginalSourceHeapGrowth.lean) and [entry-budget resources](../wasm-interpreter-proof/SectorLispWasm/RepairedOriginalSourceResources.lean) derive child budgets, allocations and temporary GC copy-space from one original finite call budget. [Resource certificate construction](../wasm-interpreter-proof/SectorLispWasm/RepairedOriginalResourceCertificates.lean) annotates EVERY recursive node of the [exact original all18 source](../wasm-interpreter-proof/SectorLispWasm/RepairedOriginalResourceCost.lean), retaining frozen READ, all PRINT aliases and both GC orders; [erasure](../wasm-interpreter-proof/SectorLispWasm/RepairedOriginalResourceProperties.lean) proves exact original semantics and exposes capacities. The [paired entry-budget callers](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedOriginalBudget.lean) derive their allocation/GC scratch duties and construct full actual application/ordinary/Evlis/anonymous/frozen-READ returns under the same general child contracts. These source resource certificates require an explicit sufficient entry heap/name budget and do not assert every actual success meets it. Encoding, original metadata annotation completeness, full machine mutual construction, PRINT refinement and initialized/admitted host success/failure remain open. [Verify entries](../audit.md#original-recursive-resource-certificates-and-paired-entry-budgets).

The [actual Evlis head/tail failure](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedEvlisFailure.lean) constructs the completed head, saved tail arguments and tail17 zero-fuel abort, retaining full returned store/memory/source heap map and prior I/O with the native/label/local/allocation continuation suspended. The [returned-runtime abort proof](../wasm-interpreter-proof/SectorLispWasm/RepairedEvaluatorZeroAbort.lean) also exposes the older contract's extra input reserve: exact exhaustion through it requires empty input. [Exact-cost inputs](../wasm-interpreter-proof/SectorLispWasm/RepairedExactEvaluationInputs.lean) keep the same raw/host/capacity duties and charge only the finite source ticks. [Original NIL, QUOTE and symbol lookup](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedExactBase.lean) construct the stronger full paired contract; [their precise Evlis failure paths](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPreciseEvlisFailure.lean) allow remaining input and retain QUOTE's actual global11 write. Generic head composition still requires its uniform precise child proof. Precise READ, other recursive heads, accumulated import failures and complete interpreter failure remain open. [Verify entries](../audit.md#exact-fuel-and-evlis-failure-after-completed-heads).

The [exact original scanner cost](../wasm-interpreter-proof/SectorLispWasm/ColdScanPreciseCost.lean) charges only the consumed prefix while retaining the full unread queue. The [precise parser mutual induction](../wasm-interpreter-proof/SectorLispWasm/RepairedReadPreciseMutualCorrect.lean) constructs all five original Read/Object/List branches with full state, heap/names, frames and ordered I/O. [Actual native31](../wasm-interpreter-proof/SectorLispWasm/RepairedRawPreciseReadValue.lean) and [complete paired Apply19](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPreciseApplyRead.lean) retain the one pending reset, both returns, mapped result, raw-record state, exact counters and memory growth. [Original frozen named READ](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPreciseFrozenRead.lean) and [refreshed named READ](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPreciseNamedRead.lean) separately construct the SAME precise paired Eval result from their original metadata witnesses. Exact cost (plus the actual Apply tick) suffices even with input remaining. Representation, finite source/physical/host capacities and the frozen initial protected domain remain explicit; original metadata annotation, all18 evaluator integration, PRINT alias correspondence, accumulated import failures and initialized/admitted host correctness remain open. No whole-interpreter checkbox is closed. [Verify entries](../audit.md#exact-cost-original-read-and-complete-paired-callers).

The [exact recursive prefix](../wasm-interpreter-proof/SectorLispWasm/RepairedExactEvaluationPrefix.lean) feeds the SAME precise paired contract through [Evcon](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPreciseEvconCases.lean), [application](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPreciseApplication.lean), [ordinary Eval](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPreciseOrdinary.lean), [Evlis](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPreciseEvlis.lean) and [anonymous Apply](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPreciseAnonymous.lean). [Original source wrappers](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPreciseOriginalSourceBranches.lean) derive liveness/frontier/closure/trace duties, and [one sufficient original budget](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPreciseOriginalBudget.lean) derives allocation/collector capacities. [Mixed collection](../wasm-interpreter-proof/SectorLispWasm/RepairedPreciseSavedCollector.lean) retains the parent saved map, full state and ordered I/O. [Actual collector zero-fuel abort](../wasm-interpreter-proof/SectorLispWasm/RepairedCollectorZeroAbort.lean) executes collect16's frontier save before copy15's tick/abort4 and preserves the pending GC continuation. Full mutual child discharge, metadata/encoding closure, original PRINT correspondence, READ-before-GC failure composition and initialized/admitted host correctness remain open. No whole-interpreter checkbox is closed. [Verify entries](../audit.md#exact-cost-original-recursive-evaluator-and-collector).

[Original READ before actual collector failure](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPreciseApplicationAbort.lean) now constructs the application20 prefix, every finite original READ parser branch, its native31/Apply19 returns, and then collect16 frontier-save/copy15 zero-fuel abort4. A genuine NIL Evlis17 specialization needs no child IH. Full returned heaps/names/maps/raw globals/memory, remaining input and earlier ordered I/O survive; the exact pending continuation cannot resume. Initial representation, protected field domain, the original NIL argument fetch and host/physical capacities remain explicit. Initialized reachability, full all18 induction, metadata/PRINT correspondence and other host/failure paths remain open. No whole-interpreter checkbox is closed. [Verify entries](../audit.md#original-read-before-actual-collector-failure).

[Original nonempty READ and recursive fuel failure](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPreciseOrdinaryAbort.lean) now executes [QUOTE/NIL/alloc12 to form the actual argument cell](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPreciseQuotedReadAbort.lean), every original finite READ31 parser branch and Apply19 return, then collect16/frontier-save/copy15 zero-fuel abort. The failure propagates through actual Eval22/native21/global11 and an enclosing Evlis17 head. Concrete READ/head paths need no child IH or future failed run: full READ-prefix heap/names/maps/raw counters/memory, earlier ordered I/O and remaining input survive, and the exact parent tail/alloc12 continuation cannot resume. Initial source liveness, representation/protected fields and host/physical capacities remain explicit. Initialized reachability, all18 mutual induction, metadata/PRINT correspondence and arbitrary other guards/import failures remain open. No whole-interpreter checkbox is closed. [Verify entries](../audit.md#original-nonempty-read-and-recursive-fuel-failure).

[Exact-cost original paired ATOM/EQ/CAR/CDR/CONS](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPrecisePrimitives.lean) construct complete actual Apply19, final paired/raw state/maps/counters/memory and ordered observations, retaining arbitrary unread input with only the original one/two ticks. Every actual fetch is derived from the source heap bijection and defined partial atomic fields; CONS constructs paired allocation with explicit capacity. Together with prior [Eval NIL/QUOTE/symbol](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedExactBase.lean) and [Evlis NIL](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPreciseApplicationAbort.lean), all nine pure bases have no child IH. Initial representation/defined-field/capacity duties remain explicit; PRINT/metadata, all18 mutual induction, initialized/admitted host and full failure scope remain open. No whole-interpreter checkbox is closed. [Verify entries](../audit.md#exact-cost-original-paired-primitive-bases).

[Original paired PRINT transport](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPrintTransport.lean) covers every finite object/proper/cons/dotted/argument rule at an arbitrary current heap pairing. [Exact register traces](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPrintRegisterTrace.lean) include silent NUL clearing and accept any incoming AX/DX, preserving the same requests/cost without a target source/run premise. [Full precise PRINT result](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPrintTraceResult.lean) constructs actual Apply19/PRINT28, complete paired/raw state/maps/counters/memory/ordered I/O and arbitrary remaining input from the original tree, conditional on the displayed computed AX match and mapped result width. Short names can retain relocated DX in AX; these encoding duties are explicit and not claimed universally. All original aliases/both GC orders, metadata, all18 induction, initialization/admitted host and full failure scope remain open. No whole-interpreter checkbox is closed. [Verify entries](../audit.md#original-paired-print-register-traces).

[Two-character PRINT stability](../wasm-interpreter-proof/SectorLispWasm/RepairedPrintRegisterStability.lean) proves exact source register traces lose dependence on both incoming AX/DX after two character operations, retaining silent NUL clears and arbitrary further operations, with final AX below 32768. For a fitting original returned alias, this derives both computed target AX match and mapped result width and constructs complete actual Apply19/PRINT28/full precise paired state/I/O/input/cost. The original source generates the trace; two-character shape/original fit remain explicit. Short traces/non-fitting original aliases, metadata/all18 induction/initialized host/full failure remain open. No whole-interpreter checkbox is closed. [Verify entries](../audit.md#two-character-print-register-stability).

[Original cell PRINT source shape and full precise calls](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPrintCellTrace.lean) derive two-character register traces from every finite original proper/cell-tail/dotted list, including nested lists/empty names/both NIL and non-NIL argument markers. For a fitting original returned alias, this constructs full actual Apply19/PRINT28/precise paired state/maps/raw counters/memory/ordered I/O/arbitrary unread input with exact cost+1, deriving target AX matching and mapped width. ORIGINAL NamedPrintCost and unchanged names boundaries are retained. Original fit and initial paired/raw/host duties remain explicit; no whole-heap8192 bound, DX agreement, supplied trace, child IH or future target run. Non-fitting original aliases, atomic short-name branches, metadata/all18 mutual/initialized host/full failure stay open. No whole-interpreter checkbox is closed. [Verify entries](../audit.md#original-cell-print-source-shape-and-precise-calls).

[Original atomic PRINT register classification](../wasm-interpreter-proof/SectorLispWasm/RepairedPrintAtomRegisters.lean) derives the complete zero/one/many-name/NIL-marker AX formula and constructs exact mapped-environment atomic source registers, retaining all short cases. [Full precise atomic calls](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedPrintAtom.lean) derive target AX match/mapped width and construct complete actual Apply19/PRINT28/paired state/maps/raw counters/memory/ordered I/O/arbitrary unread input/exact cost+1 for a fitting original returned alias, either under static name/marker stability or for ALL names with a live ORIGINAL atomic environment. ORIGINAL NamedPrintCost metadata/name boundaries remain intact. No whole-heap8192 bound, supplied trace, DX agreement, child IH or future target run. Non-fitting aliases/short cell-environment branches/metadata/all18 mutual/initialized host/full failure remain open; no whole-interpreter checkbox is closed. [Verify entries](../audit.md#original-atomic-print-registers-and-precise-calls).

[Canonical AL clearing](../wasm-interpreter-proof/SectorLispWasm/RepairedPrintClearPointer.lean) derives exact encoded word/returned fit/liveness from any live original environment, including large cell aliases. [ALL original PRINT trees and actual raw values](../wasm-interpreter-proof/SectorLispWasm/RepairedPrintAtomCanonical.lean) construct complete actual Apply19/PRINT28 for every finite original alias/name/list/argument marker, including short cell environments, with full paired state/maps/raw counters/memory/ordered I/O/arbitrary unread input/exact cost+1. Target source/run and returned width/liveness are conclusions; original-fit/stable-name/trace premises are absent. ORIGINAL NamedPrintCost metadata/name boundaries remain intact. The actual value has an explicit register/decoded-word shape, separate from mapped original alias identity; existing counterexamples are preserved. Initial paired/raw/host representation/environment liveness, full typed source/all18/metadata/initialized host/arbitrary failure remain open. No whole-interpreter checkbox is closed. [Verify entries](../audit.md#all-original-print-trees-and-actual-raw-returned-values).

[Recursive PRINT host failures](../wasm-interpreter-proof/SectorLispWasm/NameRecursiveHostFailure.lean) construct arbitrary successful name33 prefixes before actual output/event exceptions, retaining exact tick store/earlier I/O and every suspended caller context. [Atom object34](../wasm-interpreter-proof/SectorLispWasm/ObjectRecursiveHostFailure.lean), [native35 with any tail](../wasm-interpreter-proof/SectorLispWasm/ListRecursiveHostFailure.lean), and [cell object34→list35→atomic object34](../wasm-interpreter-proof/SectorLispWasm/ObjectCellHostFailure.lean) construct entry ticks/CAR/CDR reads/marker/name prefixes before those failures; local5/tail/return/LF/register suffixes cannot resume. No child failure/future run is supplied. Initial name/heap/memory/fuel/capacity/no mutations explicit; mutation/list-tail/Apply19PRINT28/Eval/GC/initialized host/signed-count/all failure scope still open, as do original typed aliases/all18/metadata/mixed-GC/full success. No whole-interpreter checkbox is closed. [Verify entries](../audit.md#recursive-print-output-and-event-failure-execution).

[Complete actual Apply19/PRINT28 host limits](../wasm-interpreter-proof/SectorLispWasm/RepairedApplyPrintHostFailure.lean) construct entry tick/dispatch/both field reads/hit17/register packing/BOTH NIL-CR and non-NIL markers/atom object34/arbitrary successful name33 prefixes before output/event exceptions. [Raw-record entry](../wasm-interpreter-proof/SectorLispWasm/RepairedRawPrintHostFailure.lean) derives name bytes/non-NUL/atom/memory capacities from current ORIGINAL records. Exact tick store/earlier I/O/all suspended Apply/PRINT/object/name/decoder/return contexts remain; no name-memory oracle/child failure/future run/normal resumption. Initial raw state/fetch/fuel/host capacities/no mutations explicit; recursive Eval/list-tail/GC/mutation/initialized host/signed-count/all failure and original typed all18/aliases/metadata/mixed-GC/success remain open. No whole-interpreter checkbox is closed. [Verify entries](../audit.md#complete-raw-apply19-print28-host-limit-failures).

[Complete application20 PRINT faults](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedApplicationPrintHostFailure.lean) construct a successful precise Evlis prefix then actual raw Apply19/PRINT28 atomic name-prefix output/event faults; original single QUOTE/NIL/alloc12 needs no child IH. [Ordinary Eval22](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedOrdinaryPrintHostFailure.lean) constructs the entry tick/CAR-CDR/native21/dynamic11 before that entire application path. [Full raw fault state](../wasm-interpreter-proof/SectorLispWasm/RepairedPrintFaultState.lean) preserves heap/cache/ordered records/limits/pending input/dynamic count/memory with exact fuel/wrapping steps. Paired maps, earlier I/O and all suspended native/collector/PRINT callers remain; no future failure/run/normal return. Initial source/raw/liveness/allocation/fuel/host capacities and no mutations explicit. Other guards/import/GC/mutation/initialized host failures and original all18/aliases/metadata/mixed-GC/success stay open; no whole checkbox is closed. [Verify entries](../audit.md#full-application-and-ordinary-eval-print-host-faults).

[Complete cell-first Apply19/PRINT28 faults](../wasm-interpreter-proof/SectorLispWasm/RepairedApplyPrintCellHostFailure.lean) construct BOTH markers/cell34/list35/open40/atomic head34/arbitrary successful name33 prefix before output/event faults, retaining ANY list tail. [Raw entry](../wasm-interpreter-proof/SectorLispWasm/RepairedRawPrintCellHostFailure.lean) derives names from current ORIGINAL records. [Application20](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedApplicationPrintCellHostFailure.lean) and [Eval22](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedOrdinaryPrintCellHostFailure.lean) construct original cell-valued QUOTE/NIL/alloc12, preserving the existing cell and full paired maps/raw prefix/fault state/earlier I/O/pending callers. No child IH/future failure/run/normal return; initial source/raw/liveness/allocation/fuel/host capacities/no mutations explicit. Successful list-head/tail failures, other guards/import/GC/mutations/initialized host/signed counts and original all18/aliases/metadata/mixed-GC/success remain open; no whole checkbox closes. [Verify entries](../audit.md#complete-cell-first-print-application-and-eval-host-faults).

[Original successful heads then dotted faults](../wasm-interpreter-proof/SectorLispWasm/ListDottedHostFailure.lean) construct native35 entry/fields/marker and ANY finite original head before non-cell/non-NIL/hit37/249/object34/name-prefix output/event faults; close41/put32 remains pending. [Cell-tail faults](../wasm-interpreter-proof/SectorLispWasm/ListConsHostFailure.lean) construct actual block/hit36/nested35/space32/atomic head/name-prefix faults, retaining ANY further tail and both list callers. [Dotted raw state](../wasm-interpreter-proof/SectorLispWasm/RepairedRawListDottedHostFailure.lean) and [cell-tail raw state](../wasm-interpreter-proof/SectorLispWasm/RepairedRawListConsHostFailure.lean) derive names from current ORIGINAL records and retain FULL raw head/fault states, exact counters/I/O/frames. Head execution is source-generated, with reserve=0 and separate output/event capacity duties; no head IH/future failure/run/successor state. Initial source/raw/fuel/capacities/no mutations explicit. Deeper/mixed/Apply-Eval/guard/import/GC/mutation/initialized-host/signed-count failures and original all18/aliases/metadata/mixed-GC/success remain open; no whole checkbox closes. [Verify entries](../audit.md#original-successful-list-heads-before-tail-host-faults).

[Object34 successful-head tail faults](../wasm-interpreter-proof/SectorLispWasm/ObjectCellTailHostFailure.lean) construct the real cell native entry/tick/tag/arguments and ANY finite ORIGINAL successful head, then dotted or cell-tail nested atomic head name-prefix output/event failure. Every object/list/close41/ANY further tail continuation stays pending; exact counters charge headCost+2 before the tail and retain earlier I/O and frames. [Full raw states](../wasm-interpreter-proof/SectorLispWasm/RepairedRawObjectCellTailHostFailure.lean) derive names/heap from current ORIGINAL records and reconstruct both FULL raw head/fault states. No head IH, child failure, future run or successor raw state; initial source/raw/fuel/separate capacities/no mutations explicit. Complete Apply-Eval callers for these tail paths, deeper/mixed/other guards/import/READ-GC/mutation/initialized-host/signed-count failures and original all18/aliases/metadata/mixed-GC/success remain open; no whole checkbox closes. [Verify entries](../audit.md#original-successful-heads-and-tail-faults-through-object34).

[Apply19/PRINT28 successful-head tail faults](../wasm-interpreter-proof/SectorLispWasm/RepairedApplyPrintTailHostFailure.lean) construct actual Apply19 tick/dispatch/BOTH argument reads, PRINT28 hit17/register packing/BOTH markers and ANY finite ORIGINAL successful head before dotted or cell-tail nested atomic head name-prefix output/event failure. Exact headCost+3/full head-fault states, earlier ordered I/O and initial-store frames survive; every Apply/object/list/close41/decoder/return/ANY further tail continuation remains pending. [FULL raw-record states](../wasm-interpreter-proof/SectorLispWasm/RepairedRawApplyPrintTailHostFailure.lean) derive physical names/heap from current ORIGINAL records and reconstruct BOTH stores. No head IH, child failure, future run or successor raw state; initial original source/raw/fetch/fuel/separate capacities/no mutations explicit. Paired Evlis/application20/Eval22 tail-fault callers, deeper/mixed/other guards/import/READ-GC/mutation/initialized-host/signed-count failures and original all18/aliases/metadata/mixed-GC/full success/failure remain open; no whole checkbox closes. [Verify entries](../audit.md#original-successful-heads-and-tail-faults-through-apply19-print28).

[Paired original Apply19 tail faults](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedApplyPrintTailHostFailure.lean) construct the SAME full native failure from ORIGINAL finite head/fetches at ANY current paired raw heap. Source induction supplies SAME requests/cost with ANY incoming registers and constructs the head output registers; no target source/run, DX agreement, register stability or fitting alias is assumed. Atomic heads including empty names and arbitrary finite nested lists remain, with both FULL raw head/fault states, exact counters, ordered I/O, frames and all pending callers. Paired Evlis/application20/Eval22 tail-fault callers and all remaining original whole-interpreter duties stay open. [Verify entries](../audit.md#original-successful-heads-and-tail-faults-through-apply19-print28).

[General application20 tail faults](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedApplicationPrintTailHostFailure.lean) construct the SAME precise Evlis prefix with ANY ordered READ/PRINT events and BOTH original NIL/non-NIL markers, including exact CR/LF requests, before full Apply19/PRINT28 with ANY finite ORIGINAL successful head and a dotted/cell-tail host fault. This general result uses one explicit precise Evlis success IH. [Genuine QUOTE/NIL/alloc12 application](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedQuoteApplicationPrintTailHostFailure.lean) and [ordinary Eval22](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedOrdinaryPrintTailHostFailure.lean) construct their four/five-tick child prefixes without child/head IH. All THREE full raw states, current original pair/map, memory growth, consumed input, exact counters, earlier I/O, combined effects and PRINT frames survive; every remaining collector/caller stays suspended. Initial original source/fields/pairing/raw/fuel/separate capacities/no mutations remain explicit. Other branches, deeper mixed tails, arbitrary recursive fuel, mutation/import/READ/GC failures and the full original all18 success/failure relation remain open. The two result definitions are observation contracts rather than extra execution proofs. [Verify the six entries](../audit.md#original-evlis-application-and-ordinary-eval-print-tail-faults).

[Enclosing Evlis17](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedEvlisPrintTailHostFailure.lean) and [Evcon18 predicate](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedEvconPredicatePrintTailHostFailure.lean) now construct genuine ORIGINAL QUOTE/NIL/alloc12 and full PRINT successful-head then dotted/cons atomic-tail host faults without child/head IH. [Selected Evcon18](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedEvconSelectedPrintTailHostFailure.lean) retains ANY ordered READ/PRINT successful predicate trace, re-fetches CURRENT original clauses and constructs the selected failing body with one explicit precise predicate success IH. All THREE full raw PRINT states, current original pair/map, saved environment, memory growth, consumed input, exact counters, combined earlier I/O and PRINT frames survive; every unexecuted tail/collector/branch/caller stays suspended. Initial original source/fields/pairing/raw/exact fuel/separate capacities/no mutations remain explicit. The shared observation contract is not another execution proof. Deeper arbitrary recursive paths and all remaining original whole-interpreter duties stay open. [Verify the six entries and preserved semantic fork](../audit.md#original-evlis-and-evcon-enclosing-print-tail-faults). The exact WASM semantics pin is now retained in the owner fork [jcguu95/iris-wasm-lean](https://github.com/jcguu95/iris-wasm-lean), with GitHub Actions disabled and the existing semantic code and other dependency pins unchanged.

Full Eval22/native21/dynamic11/COND18 now constructs [predicate PRINT tail faults](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedConditionalPredicatePrintTailHostFailure.lean) and [selected-body PRINT tail faults](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedConditionalSelectedPrintTailHostFailure.lean), retaining actual label0/return/dynamic/native contexts. The selected path preserves ANY ordered successful predicate READ/PRINT trace and CURRENT original clause refetch with one explicit precise predicate success IH. [Evlis17 after a completed head](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedEvlisTailPrintHostFailure.lean) constructs its saved tail and genuine QUOTE/NIL/alloc12/PRINT successful-head then dotted/cons atomic-tail host fault, retaining all FOUR full raw stores, BOTH saved-map stages, intermediate memory growth, exact counters, earlier I/O and consumed input; the outer allocation remains pending. It uses one explicit successful Eval head IH, with no failed-tail/PRINT-head IH or future target run/failure/state. All initial original source/fields/old pointers/frontier/trace/pairing/raw/exact fuel/separate capacities/no mutations remain explicit. The new observation contract is not an extra execution proof. Other deeper/mixed paths and all remaining original whole-interpreter duties remain open. [Verify the six entries](../audit.md#full-conditional-and-completed-head-evlis-print-tail-faults).

[Skipped Evcon18 tail faults](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedEvconSkippedPrintTailHostFailure.lean) now complete ANY precise successful NIL predicate trace, re-fetch the CURRENT original tail, execute hit8 and recursive18, then construct genuine QUOTE/NIL/alloc12/PRINT successful-head and dotted/cons atomic-tail host failure. [Full Eval22 COND wrappers](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedConditionalSkippedPrintTailHostFailure.lean) retain native21/dynamic11/hit3 and suspended label0/return/dynamic/native contexts. Only a successful predicate IH remains explicit; no failed-tail/PRINT-head IH or future target run/failure/state. All THREE raw PRINT states, current maps/saved environment, memory growth, exact counters, consumed input and combined earlier I/O survive. Initial original source/fields/old pointers/frontier/trace/pairing/raw/exact fuel/separate capacities/no mutations remain explicit. Arbitrary deeper/mixed paths and the remaining original whole-interpreter duties stay open. [Verify the four entries](../audit.md#skipped-evcon-and-full-cond-print-tail-faults).

[Original READ success and Evlis tail faults](../wasm-interpreter-proof/SectorLispWasm/RepairedPairedOriginalReadEvlisTailPrintHostFailure.lean) construct full actual Eval22/native21/dynamic11/application20 from genuine original QUOTE/NIL/alloc12, any finite ORIGINAL READ Apply19/native31 and the original collector16 result. Both precise successful children are constructed internally, with the original PrimitiveSourceMetadata, protected atomic fields and mixed collector result retained. Evlis17 then constructs its saved-tail QUOTE/PRINT successful head and dotted/cons atomic-tail host failure, preserving all FOUR raw states, BOTH saved maps, intermediate memory growth, exact counters, current names/input and ordered earlier I/O; outer allocations and every unexecuted return stay suspended. The source collector derives the frontier and the named full Eval source derives the I/O trace; neither is an extra premise. No successful-head/failed-tail/PRINT-head IH, future target execution or GC identity premise. Initial original source validity/fields/old pointers/collector/peak/heap-name capacity, current tail/PRINT source, separate host capacities and no mutations remain explicit. Other full original all18/metadata completeness/mixed-GC/typed aliases/arbitrary fuel/remaining guards/import/mutations/host/init correspondence duties stay open. [Verify exactly three entries](../audit.md#original-read-success-and-evlis-print-tail-faults).

## Validation and preserved evidence

The proof entries and their assumptions are recorded in [audit.md](../audit.md). Existing slim native regressions passed256 differential checks and layout/capacity boundary tests; they are finite tests, separate from Lean proofs. Historical evidence and detailed milestones are preserved in the [verification archive](../docs/verification-archive.md) and Git history. The count of checked boxes is not an estimate of remaining proof time.

## Original READ uniqueness

[OriginalReadDeterminism](../wasm-interpreter-proof/SectorLispWasm/OriginalReadDeterminism.lean) proves that any two finite original
READ derivations from the same complete reader state and context return the
same complete state, typed pointer and ordered BIOS events. The costed theorem
also proves identical tick costs by mutual induction over the original
reader/object/list rules. The uncosted theorem derives both cost witnesses
internally; it requires no machine run, canonical fields, ASCII restriction or
source metadata normalization. This is a source correspondence dependency,
not a full interpreter simulation or a completion of the remaining requirements.
Work aided by Muse Spark and Codex.

## Fixed original READ field diagnostic

[OriginalFrozenReadEvalGap](../wasm-interpreter-proof/SectorLispWasm/OriginalFrozenReadEvalGap.lean) proves that **every** original READ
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

## Actual logical count-update mapping

[The logical-to-physical update proof](../docs/wasm-signed-host-count.md#logical-count-updates-through-actual-initialized-frames)
shows that every changed physical count slot1 after an actual initialized-call
prefix comes from logical global1 in the common current/nested frame instance.
Real hosts preserve globals. Active native opcode ownership, numerical count and
saved-mark bounds remain open; no original unchecked requirement is closed.

## Dynamic count-writing scope

[Actual execution-scope proofs](../docs/wasm-signed-host-count.md#direct-write-provenance-in-actual-execution-scopes)
show that every initialized-call prefix keeps its enclosing scope free of count
writes. A changed physical countslot1 must cross an actual child local-frame
reduction, with exact label contexts. Precise native address/PC, saved-mark
provenance and numerical bounds still require proof. All16 original unchecked
boxes remain open; the expanded leaf checklist below retains the original all18
source/metadata/mixed-GC/raw-alias scope.

## How to read the expanded remaining checklist

The previous16 open boxes included5 parent duties and11 child duties; they were
not16 independent large gaps. Their original wording and completion criteria are
retained above. The expanded tree has34 actionable open leaf gates across the
same5 duties. Counting all open parents and children together now gives50, which
is not a useful progress measure. Leaf gates have different sizes; these counts
do not imply a completion percentage or time estimate.

[The evidence and dependency checklist](../docs/wasm-proof-checklist.md) separates
verified count/frame prerequisites from remaining native ownership, saved-mark,
resource and original-source duties. A proved prerequisite does not automatically
complete its parent requirement.

## Native origins and exact innermost count writer

[The native-frame origin proof](../docs/wasm-native-frame-origins.md) establishes
a concrete native-entry and real frame/code projection history for every local
frame at every initialized-call prefix. Any actual physical count change has
an exact innermost logical1 write leaf with entry address12 or16. Core label/local
contexts, both memory.grow alternatives and typed saved-hole host resumptions
are included. Full parent-prefix/store/world correlation, native PC/mark
provenance and numerical bounds still require proof. All34 original expanded
leaf gates and the full all18 source scope remain open.

## Stateful count-write and actual parent configuration journals

[Stateful count-write contexts](../docs/wasm-stateful-count-write.md) associate the
same innermost logical1 leaf with its concrete entry12/16 and correlated scope
BrowserRun. [Actual parent journals](../docs/wasm-journal-frame-origins.md) locate
all surviving native entries inside historical invocation source/result slices
and exact chronological splits of every specified real configuration journal.
The exact count-write witness still needs its journal-record/slice association,
then actual caller/PC, mark provenance and numerical bounds. These verified
prerequisites retain all5 original duties,34 open leaf gates and54 original
checked boxes; no combined original requirement is closed.

## Historical count-write association

[The same count-writing leaf and journal entry](../docs/wasm-journal-count-write.md)
now retain concrete entry12/16, its historical invocation slice, exact
chronological parent prefix/suffix and stateful scope BrowserRun together, with
complete Core contexts. Actual collect16 caller20/call-site, caller/PC/mark and
numerical prefix bounds still require proof. All5 original duties,34 open leaf
gates and54 original checked boxes remain unchanged.

The [stateful collect caller bridge](../docs/wasm-collect-caller-bridge.md) now
adds12 public declarations with strict formal-module/root/combined78 checks.
`CollectCallerBridge.initial_call_free` admits arbitrary seeded globals/memory
with actual funcs/tables/caller maps; export-index exclusion is separately
kernel-proved. `scope_caller` classifies the SAME observed native entry as20
when its actual stateful scope is not direct call16/invoke16-free. Actual
collector-event/innermost-caller extraction and application20 local3 temporal
marks remain open. No original leaf requirement is closed by these prerequisites.

The [actual collector invocation modules](../docs/wasm-collect-invoke-origin.md)
now add12 public declarations with strict formal-module/root/combined90 checks.
`CollectInvokeOwners.journal_observed_caller` retains EVERY specified collector
record's exact parent split, actual step, innermost caller20 entry/stateful scope
and source/result CoreSlice. `CollectInvokeLeaf.owned_leaf_caller` exposes that
same step's explicit invoke16 arguments and created callee frame/body. Arbitrary
seeded globals/memory and actual funcs/tables/caller maps are retained; initial
export exclusion is separately instantiated. Earlier collector-extraction notes
are superseded by these results. Temporal local3/PC/mark and numeric obligations,
generic seeded count-write coverage and full original scope remain open. No
original combined leaf gate is closed solely by these prerequisites.

[H06 native entry/opcode-origin acceptance](../docs/wasm-seeded-count-write.md)
now closes that one original leaf after explicit clause-by-clause source and
strict module/root/combined93 verification. The same count-write leaf/address12
or16 and actual parent history now cover arbitrary seeded globals/memory.
The wording and all other requirements are preserved:33 leaf gates remain open,
49 open tree boxes include ancestors, and55 boxes are checked (the original54
plus H06). All5 original parent duties and11 child duties remain open. Earlier
34-open/50-tree/54-checked notes are historical observations superseded by this
verified gate change; remaining temporal local3/mark/numeric/full-source duties
are not closed.


## Current collector-argument acceptance

[The actual collector arguments](../docs/wasm-collector-arguments.md) now verify M5.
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

[Active nested marks](../docs/wasm-active-mark-origins.md) now add14 audited entries.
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
