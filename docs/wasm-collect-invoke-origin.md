# Actual collect invocation and native caller

`CollectInvokeOwners` and `CollectInvokeLeaf` add12 public declarations. Both
formal modules, current root and combined90-declaration dependency audit pass
strict Lean4.36.0 with standard axioms and no warnings/errors/sorry. Together with
the preceding12-declaration caller bridge, they locate collect16 inside its actual
parent journal and identify its innermost native caller20. Collector arguments, nested mark order, numeric
bounds and the full original source theorem remain open.

## Exact invocation slice

[CollectInvokeOwners](../wasm-interpreter-proof/SectorLispWasm/CollectInvokeOwners.lean)
defines `DirectInvoke16` as an invoke16 source/result slice with label contexts
and no intervening child local. `OwnedInvoke16` wraps the same direct slice with
its innermost native caller origin and retains all enclosing label/local contexts.
These predicates describe source/result syntax; the actual parent journal and
`EntryObserved` attach that syntax to a real recorded Core step. They are not
successful-callee execution hypotheses.

`slice_source_origins` projects historical native origins through CoreSlice.
`slice_classify` lifts the same direct invocation through every label/local
source/result context, taking the innermost local as its native caller.
`observed_owned` excludes a direct invocation in the enclosing initial scope
using independently derived call16/invoke16 freedom.

`initial_observed_owned` derives that freedom and the historical origins from
an actual seeded initial-call journal. Initial globals/memory are arbitrary;
funcs/tables and caller maps are the actual initialized ones. Initial index≠16
is explicit. `exported_observed_owned` derives that index restriction from an
actual allocated function-export descriptor. No arbitrary generic initial16
call is silently excluded.

## Same record, chronological history and caller20

`owned_slice_caller` retains the exact source/result CoreSlice from the enclosing
step to that same innermost direct invocation scope. Its native entry is20,
located in an actual prior record with a fully stateful scope BrowserRun ending
at the current store/world and frame/code.

`journal_observed_caller` applies this result to EVERY specified collector record
in the same real initial-call journal, rather than choosing another history with
the same final state. It returns the actual chronological prefix, collector step
and suffix; the caller20 entry belongs to that prefix. The collector record's
full source/result contexts, innermost frame/code and direct invoke16 slice are
carried together. No numerical count, capacity, mark, successful-callee or
future-run hypothesis is added. Both memory.grow alternatives are covered by
the historical origin and scope-preservation proofs used here.

[CollectInvokeLeaf](../wasm-interpreter-proof/SectorLispWasm/CollectInvokeLeaf.lean)
then exposes the same scope's exact `vToEList args ++ [.invoke 16]` source and
created local-frame/body result, through an explicit CoreSlice in that enclosing
step. The source and result caller frame are equal. `owned_leaf_caller` carries
these arguments, caller20 entry, exact parent slice and stateful scope history
together. The created callee shape is retained; callee return or success is not
assumed or established by these entry results.

## Next obligations

The [original application body](../sLispCompiler/browser-interpreter/interpreter.wat)
lines197–203 saves heap_count in local3 before Evlis/Apply, then passes local3 and
local5 to collect. The [recorded application save](wasm-recorded-application-save.md)
now proves its actual parent save step in the SAME caller/collector journal and
retains local3 across the specified real suffix. The actual getLocal3/getLocal5
argument transitions, nested mark order and all numeric prefix/return/failure
bounds remain open. A static body observation alone does not establish them.

The original wrapper's numeric seed admission audit remains necessary. The
[subsequent seeded count-write module](wasm-seeded-count-write.md) extends the
historical count association to arbitrary seed globals/memory and closes H06's
native-entry/opcode-origin requirement.33 original leaves remain open; temporal
local3/mark and numeric bounds remain separate. Original frozen READ versus
ReadFields, older metadata, raw PRINT aliases, all18 source cases and all allowed
mixed-GC outcomes remain in scope.

Original frozen READ versus ReadFields, older metadata, raw PRINT aliases,
all18 source cases and all allowed mixed-GC outcomes remain in scope.

Source support, kernel verification, branch publication and upstream acceptance
remain separate evidence. This work is aided by Muse Spark and Codex. Personal
GitHub CI is not introduced; required verification remains on OD.
