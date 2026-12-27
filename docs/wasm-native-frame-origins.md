# Native entry origins and actual count-writing scopes

`NativeFrameOrigins.initialized_count_writer` now connects every actual
initialized-call finite prefix's physical count change to the exact innermost
local scope of its real logical global1 reduction. That scope has a concrete
`NativeEntry` at address12 or16, its initial/current frames and code, and a
`ScopeTrace`. This is a dynamic execution result, not just a list of available
count-writing bodies. No successful-callee, numerical count/capacity or
future-run hypothesis is added. The initial caller instance is the actual
initialized instance.

## Entries and projected histories

`NativeEntry` contains the fetched closure from the fixed function table, a real
Core native invocation and its exact created local frame/body. `ScopeTrace`
threads frames and code through real Core reductions and typed host steps.
`codeOrigins` tracks every surviving administrative local frame, including
label continuations and bodies.

`simple_origins` and `reduce_origins` preserve these origins or create one from
the actual native invocation. Returns/traps discard frames; both memory.grow
alternatives are included. `browser_step_origins` recovers the exact saved host
hole with `of_to_val`; nested resumptions use `to_of_val` to construct the actual
typed projected host step. `browser_run_origins` and `initialized_run_origins`
cover every actual finite initialized-call prefix.

The projected trace retains actual frame/code steps. Its existential stores and
host worlds are deliberately not equated between steps, and the entry witness
is not a stored proof that the whole parent execution reached that entry at a
particular historical prefix. Full store/world and parent-prefix correlations
remain separate obligations before using histories to prove numerical guards
and saved-mark bounds.

## Exact innermost count-write leaf

`DirectCountWrite` contains a real `setGlobal 1` reduction and its label contexts,
with no local descent. `OwnedCountWrite` identifies its innermost enclosing
native local scope, retaining the direct leaf, exact source/result contexts
and native origin. It carries deeper child scopes outward without confusing
them with an outer body that happens to contain another write site.

`reduce_count_write` derives the direct/owned alternative for every real Core
physical count change, using common frame maps and origins. Non-count logical
updates cannot alias physical slot1. `direct_nonfree` derives direct-write
syntax in precisely that scope; `trace_free` transports write absence along the
entry/code history, and `origin_writer`/`owned_writer` derive its concrete entry
address12 or16 from the actual allocated closure table.

`initialized_count_write` excludes a direct write in the enclosing initial-call
scope, using its proved write absence. All imported host outcomes preserve
globals. `initialized_count_writer` therefore supplies the exact innermost
logical1 leaf, its entry address12/16 and frame/code projection history.

## Validation and remaining requirements

The thirteen declarations, formal module, current root and combined audit pass
strict official Lean4.36.0 verification with `autoImplicit=false`, standard
axioms and no warnings/errors/sorry. Failed drafts and corrected integration
checks remain preserved with their source hashes and receipts.

The roadmap still has34 open leaf gates across the same5 original duties. This
result completes two more prerequisites: projected native-entry origins for all
surviving frames and exact innermost count-writer address classification. It
does not close the combined origin/PC/history gate or the numerical count/mark
gates. Actual parent-prefix/store/world correlations, application20 local3
provenance, all allocator/collector numerical prefixes and original all18
metadata/raw-alias/mixed-GC source correspondence remain open.

## Subsequent stateful strengthening

[Active stacks and stateful native histories](wasm-stateful-frame-origins.md)
add a real scope BrowserRun with correlated stores/worlds and a root-reachable
entry store/world. The earlier ScopeTrace and count-write classifier above keep
their original statements. The subsequent
[stateful count-write association](wasm-stateful-count-write.md) pairs the same
leaf and concrete entry12/16 with that stateful origin and retains complete
source/result contexts. The exact chronological parent subprefix and historical
instruction/PC relationship remain open.
