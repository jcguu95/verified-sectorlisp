# Stateful collect caller bridge

`CollectCallScopes` and `CollectCallerBridge` add 12 public declarations. Both
formal modules, the current root and the combined 78-declaration dependency
check pass strict Lean 4.36.0 with standard axioms and no warnings/errors/sorry.
They connect call-site absence to a specified native entry in the actual parent
journal. At this bridge stage, extracting the collector event's innermost caller
remained open. The [subsequent invocation modules](wasm-collect-invoke-origin.md)
now supply that association and exact argument slice; PC/mark/numeric gates
remain open.

## Current scope and actual prefix invariants

[CollectCallScopes](../wasm-interpreter-proof/SectorLispWasm/CollectCallScopes.lean)
defines freedom from direct call16 and invoke16 in the current native scope.
Label bodies and continuations are tracked; a child local is a separate scope.
`simple_free`, `reduce_free` and `browser_step_free` preserve that property
through actual Core steps and exact typed host resumptions. The actual instance
function mapping identifies logical indices with addresses; actual allocated
empty tables exclude successful indirect invocation. Both memory.grow
alternatives are covered.

`browser_run_free` uses current/all nested frame maps and the table invariant
at every real prefix. Those invariants are derived in the bridge from existing
execution theorems, rather than added as numerical or successful-callee
hypotheses. `initialized_run_free` covers restored initial calls with an explicit
initial index distinct from16. It does not silently exclude arbitrary initial
collect calls from a generic theorem.

## Export, seed and historical scope

[CollectCallerBridge](../wasm-interpreter-proof/SectorLispWasm/CollectCallerBridge.lean)
proves `exports_not_collect` and `export_index_ne` from the actual allocated
export descriptors, separately from the execution theorem. The original wrapper
uses the named run/read/evaluate exports. This evidence supplies an initial
index restriction when that export selection is actually instantiated.

`initial_call_free` covers arbitrary initial globals/memory with actual fixed
funcs/tables and the common caller instance. This retains the original wrapper's
seeded store, rather than restricting the result to warmup defaults. It adds no
count/capacity bound, successful-callee or future-run premise. The source wrapper
and its seed writes are recorded in the
[expanded acceptance register](wasm-expanded-gates.md).

`slice_result_frames` projects current and nested frame instances through an
exact historical CoreSlice. `scope_run_free` locates a specified native entry in
the same actual parent journal, obtains its actual prefix and record step, and
derives all stateful scope-prefix frame/table invariants. Root globals/memory
are arbitrary; root funcs/tables/current and nested frame maps are explicit.

`scope_caller` proves that the SAME observed native entry has address20 when its
actual current stateful scope code is not call16/invoke16-free. It uses the
actual entry closure lookup and body absence transport, together with the
fixed allocated caller graph. It preserves the entry record, historical slice
and actual scope BrowserRun. This is stronger than available-body membership;
it still requires the actual collector event to be associated with that scope.

## Remaining proof

Extract the actual invoke16 source/result slice through complete label/local
contexts, identify its innermost native caller in the same journal, and apply
`scope_caller`. Exclude the enclosing root using the actual exported initial call
and `initial_call_free`. Then derive application20 local3's saved pre-Evlis count
at the same collect call, nested mark order and all numeric prefix/return/failure
bounds. The original seed admission audit, frozen READ/ReadFields distinction,
all18 cases, raw PRINT aliases and all allowed mixed-GC outcomes remain open.

Sources, strict verification, public delivery and upstream acceptance are
separate evidence. This work is aided by Muse Spark and Codex. Personal GitHub CI
is not introduced; required verification remains on OD.
