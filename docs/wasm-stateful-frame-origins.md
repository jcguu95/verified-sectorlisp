# Active stacks and stateful native-frame histories

`ActiveStackShape.initialized_run_shape` and
`StatefulFrameOrigins.initialized_run_origins` strengthen native-frame history
for every finite actual initialized-call execution. The initial caller, native
index and arguments remain arbitrary. Neither result assumes a successful
callee, numerical count/capacity bounds or a future successful run.

## Active administrative stack

`ActiveStackShape` distinguishes the active label/local chain from passive code.
Label continuations and code following a non-value focus contain only basic
instructions. Constant prefixes frame the active chain. Consequently a store
or host-world change cannot leave a dormant administrative local history in a
passive continuation or suffix.

`simple_shape`, `reduce_shape` and `browser_step_shape` cover real simple/Core
reductions, label/local contexts, calls, returns, traps and both memory.grow
alternatives. Exact saved host holes are recovered with `of_to_val`.
`browser_run_shape` and `initialized_run_shape` transport the property through
all finite real executions. `focus_shape` exposes the active focus and passive
suffix; `plain_basic` supplies the basic-only membership witness.

## Stateful origins

`StatefulFrameOrigins.NativeEntry` records the actual native closure lookup,
real Core invocation and exact created frame/body. `NativeOrigin` now contains
a real scope `BrowserRun`, starting at that entry's store/world and ending at
the actual current store, world, frame and code. Adjacent steps share their
actual intermediate configurations. This strengthens the independent
existential stores/worlds of `NativeFrameOrigins.ScopeTrace`.

The entry store/world also has a `Reached` witness: a real execution from the
parent root reaches those values with a concrete outer frame/code witness.
Core local steps append actual internal reductions to each surviving scope's
history. Typed host resumptions append the actual projected host `BrowserStep`
with the same response and returned store/world. Active-stack shape ensures
passive contexts contain no old local origins that require an unrelated state
transition. `reduce_origins`, `browser_step_origins`, `browser_run_origins` and
`initialized_run_origins` prove this for every actual finite initialized-call
execution, including failures represented by the model.

## Precise limits and remaining gates

`Reached` certifies an execution from the same root to the entry store/world;
it does not retain a proof that its actions are a chronological subprefix of
the particular parent run being analyzed. The outer frame/code witness is not
related to the historical active invocation slice. Native PC and caller/mark
provenance therefore remain open. The scope history itself is stateful and
fully correlated; the entry-to-parent-history relationship is still incomplete.

The earlier `NativeFrameOrigins.initialized_count_writer` classifies the exact
innermost count-writing scope as native12/16. The subsequent
[stateful count-write association](wasm-stateful-count-write.md) now pairs the
same direct leaf and concrete entry12/16 with the new stateful origin and
retains complete source/result contexts. Historical chronological parent
subprefix, invocation/caller/PC ownership, application20 local3 saved marks,
and all numerical allocator/copy/collector prefix bounds remain required before
discharging signed host mutation guards.

The existing signed-host bridge's count≤limit≤1m premise is sufficient, not an
already proved fact for all original metadata and failed executions. The
wrapper accepts supplied initial counts through `seed`; arbitrary native entry
arguments also do not establish collector mark bounds. Original admission,
source and caller hypotheses must be derived without silently narrowing scope.
Both memory.grow branches remain required: qualified `reduce_det` does not
provide unconditional successor equality.

The ten active-stack and six stateful-origin declarations, both formal modules,
the current root and a combined41-declaration dependency audit pass official
Lean4.36.0 with `autoImplicit=false`, standard axioms and no warnings/errors/sorry.
Failed drafts and strict-check receipts remain in the OD checkpoint. The
roadmap's same5 original duties,34 open leaf gates and54 original checked boxes
remain unchanged. These are two additional verified prerequisites, not closure
of the combined historical origin/PC or numerical gates. Original all18 cases,
frozen READ/ReadFields, older metadata, raw aliases and mixed-GC outcomes remain
in scope. Personal repository CI remains disabled.

Development aided by Muse Spark and Codex.

## Subsequent parent-journal result

[Actual parent configuration journals](wasm-journal-frame-origins.md) now locate
native entries at exact chronological prefix/suffix splits and historical
invocation slices for every surviving local frame in every specified real
initialized-call journal. The earlier statement above retains its original
scope. The exact count-writing leaf still needs its same-entry journal/slice
association; caller/PC, saved-mark and numerical bounds remain open.
