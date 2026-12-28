# Active nested marks in the same original history

Four modules add14 audited entries that derive chronological active-mark
provenance at arbitrary actual prefixes. M1–M5 remain verified. Numerical
ordering of mark values and their required bounds remain open, so M6, M7 and
H07 are not checked by this increment. All33 original leaves remain open.

## Arbitrary current application prefixes

[ApplicationAnyPrefix](../wasm-interpreter-proof/SectorLispWasm/ApplicationAnyPrefix.lean)
classifies EVERY supplied native20 projected prefix. Either its current caller
is still in one of the five pre-save phases, or the same first five executed
parent records contain the actual setLocal3 save. The latter case retains the
actual global1 lookup, exact save embedding, real prefix and remaining run,
and that saved value in the current caller local3. No future collector,
successful child or global-presence premise is introduced. A pre-save caller
cannot currently expose a direct invoke16.

[ProjectedScopeOrigins](../wasm-interpreter-proof/SectorLispWasm/ProjectedScopeOrigins.lean)
tracks every surviving child using exactly the supplied ProjectedRun parent
records. Core steps reuse the actual source/result embedding. Typed hosts are
projected through their actual LLfill contexts, with the same reply store/world
and frame. Starting at a native basic body introduces no pre-existing child
origins; all currently active children therefore have entries and actual traces
inside that same scope prefix. No alternate journal is constructed from merely
matching actions or endpoints.

[ActiveLocalOrigins](../wasm-interpreter-proof/SectorLispWasm/ActiveLocalOrigins.lean)
locates an active local through its exact label/local source slices, derives its
native origin, and splits the same projected record sequence at any requested
prefix boundary. At any actual post-save application point, every active child
was entered after the saved mark and its entire current trace uses post-save
parent records. Actual stack shape prevents passive administrative scopes from
being treated as active children. Child return contexts discard completed
locals, so the theorem continues to quantify over currently surviving frames.

## Original journal and nested saved marks

[RecordedActiveMarks](../wasm-interpreter-proof/SectorLispWasm/RecordedActiveMarks.lean)
starts with the SAME M4 save and the specified observed outer collector in the
original initialized-call JournalRun. For EVERY split of that actual saved
suffix, it derives the real intermediate scope configuration and both actual
projected runs. The intermediate caller still holds the outer saved mark.
Every currently active descendant has the chronological original parent sublist
`[caller20, outerSave, childEntry, outerCollector]`, its actual native entry,
actual parent BrowserStep and complete current child trace within that prefix.
The final scope retains the specified collector's exact CoreSlice/DirectInvoke16,
store and world, rather than being replaced with the enclosing parent frame.

Every such descendant that is application20 is either still before its save,
or has an actual mark save with chronological parent sublist
`[outerSave, childEntry, childSave]`. Its global1 lookup, exact setLocal3
embedding, actual parent save step, same child prefix/suffix and current local3
are retained. No successful future descendant execution is assumed. The export
variant derives its initial index restriction from the actual descriptor.
Initial globals/memory and supplied initial_count remain unrestricted by these
theorems; actual Core/typed-host histories and both growth outcomes remain.

## Verification and remaining numerical duties

Current root, the public
[ActiveMarkOrigins audit](../wasm-interpreter-proof/Audit/ActiveMarkOrigins.lean)
with14 entries and previous216 related public entries are checked on OD using
the existing official Lean4.36.0 and unchanged pinned dependencies. Exact
source/output hashes and failed/successful receipts are preserved privately;
strict checks require no errors, warnings or sorry and only standard axioms.
The actual [WAT](../sLispCompiler/browser-interpreter/interpreter.wat) copy100–119,
collect120–133 and application197–203 were read for source correspondence.

These are temporal record-order results. They do not prove outerMark≤innerMark,
mark≤currentCount, mark/base/scratch bounds or heap_count monotonicity. Collect
replaces heap_count; source arithmetic and all original seed/admission cases
must be examined before proving numerical relationships. M6/M7/H07 stay open.
Frozen READ versus ReadFields, older metadata/raw PRINT aliases, all18 source
cases and all allowed mixed-GC/success/failure/host outcomes remain unchanged.
Source support, formal verification, branch delivery and upstream acceptance
remain separate. Goal/status/model, UNKNOWN handles, main and personal CI are
unchanged.

This work was aided by Muse Spark and Codex.
