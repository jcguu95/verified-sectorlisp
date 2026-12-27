# Seeded count-write origins and H06 acceptance

`SeededCountWrite` adds3 public declarations. Its formal module, current root and
combined93-declaration dependency audit pass strict Lean4.36.0 with standard
axioms and no warnings/errors/sorry. It extends the historical count-write
association to arbitrary seeded globals/memory, using only actual fixed funcs
and the initialized caller instance. No numerical, capacity, successful-callee
or future-run hypothesis is added; arbitrary initial call indices are retained.

## Exact original H06 requirement

> Extract correlated native entry/address and frame/code evolution histories for every active child local frame; derive actual count-writing owner/PC12 or16 rather than merely inspecting the closure table.

The requirement is met by the following linked declarations, under the actual
module's initial function/caller mappings. The original wrapper's seed writes
memory/globals and leaves those mappings unchanged; no seed count bound is added.

- [JournalFrameOrigins.journal_run_origins](../wasm-interpreter-proof/SectorLispWasm/JournalFrameOrigins.lean) supplies every surviving/nested local frame's observed native entry and fully stateful scope history in EVERY specified actual configuration journal. The entry record, exact historical invocation slice and chronological prefix are correlated with that same journal and current store/world/frame/code.
- [SeededCountWrite.seeded_owned_count_write](../wasm-interpreter-proof/SectorLispWasm/SeededCountWrite.lean) derives the exact innermost count-write scope for every actual count-changing step after every seeded initial-call journal. `OwnedJournalCountWrite` retains complete source/result label/local contexts from that same step to the direct opcode leaf.
- `SeededCountWrite.seeded_count_writer` and [JournalCountWrite.owned_writer](../wasm-interpreter-proof/SectorLispWasm/JournalCountWrite.lean) classify that SAME scope's concrete native entry as12 or16 and retain its direct leaf, actual entry store/world, historical invocation slice, real chronological parent split and stateful BrowserRun.
- [NativeFrameOrigins.DirectCountWrite](../wasm-interpreter-proof/SectorLispWasm/NativeFrameOrigins.lean) retains the concrete `[.basic (.const value), .basic (.setGlobal 1)]` source and actual `supdateGlob` result, with intervening label contexts and no child local. Thus the opcode owner/native address12 or16 is established from actual execution, rather than a closure-table scan alone.

Here H06's `PC12 or16` refers to the owning native function address associated
with that actual opcode/context. The temporal local-state/call-site facts needed
for application20's saved mark remain in H07. No claim is made about a numeric
instruction offset, mark value, allocation bound or successful collector return.
Both memory.grow alternatives and typed host resumptions are handled; normal
host responses preserve globals, and failed responses supply no invented normal
resumption.

## Verification and delivery

The actual source statements and constructors above were read and compared with
every clause of H06. The 3 new declarations and current root pass; the public
[93-entry execution-origin audit](../wasm-interpreter-proof/Audit/ExecutionOrigins.lean)
records exact declarations and standard-axiom checks. The gate is verified and
included in this proof branch. Public delivery is recorded by the publication
receipt; upstream acceptance is a separate status and is not claimed.

H06 is the first closed leaf in the expanded34-gate register:33 remain open,
with all5 original parent duties and11 original child duties still open. Mark
provenance/order, alloc/copy/collect numeric bounds, host mutation/limit outcomes,
original source correspondence and the final full theorem are not discharged.
Original frozen READ/ReadFields, older metadata, raw PRINT aliases, all18 cases
and all allowed mixed-GC outcomes remain in scope. The native Goal stays active.

This work is aided by Muse Spark and Codex; required validation stays on OD and
personal GitHub CI is not introduced.
