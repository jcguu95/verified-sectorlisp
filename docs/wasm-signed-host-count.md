# Signed count at the event host boundary

The existing host mutation model compares Nat cell indices to the unsigned
`i32.toNat` count. The pinned wrapper compares them to the signed integer
returned by `exports.heap_count.value`. The [source excerpts](wasm-signed-host-count-source.json)
retain the actual guard, write-before-event order and accepted heap limit.

[SignedHostMutations](../wasm-interpreter-proof/SectorLispWasm/SignedHostMutations.lean)
models that signed integer comparison without changing the existing host model.
`mutation_outcome_matches` proves equality of the complete single-mutation
outcome. `mutations_outcome_matches` covers every selected/skipped rule in an
arbitrary ordered list: normal writes preserve the exact global list, so the
same count bound justifies every later signed comparison. No successful
mutation or memory-capacity premise is required; outside-heap/outside-memory
failures and all earlier stores are retained.

`event_outcome_matches` covers complete normal replies and exceptions, including
event-limit failure after mutation writes and event push. `event_call_execution`
and `event_call_failed_execution` construct the actual typed event import call
from its Core invocation and preserve the exact resumption or terminal fault.
They use the computed signed host outcome, not an arbitrary external reply.

All five theorems retain the concrete count binding, count ≤ heap limit and
heap limit ≤ 1000000. The final whole-interpreter proof must still establish
those bounds at every admitted host boundary. The bridge models the signed
integer interface for Nat-indexed admitted mutations; it is not a full
JavaScript syntax/coercion semantics proof or a completed interpreter theorem.
The original metadata/READ scope and all remaining unchecked duties are kept.

Work aided by Muse Spark and Codex.

## Count bounds from allocation and collection

[SignedHostAllocCollect](../wasm-interpreter-proof/SectorLispWasm/SignedHostAllocCollect.lean)
derives the current exported-count bound internally at two concrete return
boundaries. `allocation_event_outcome_matches` uses the full allocator's exact
returned count update and successful limit guard. `collected_event_outcome_matches`
uses the count lookup and reduced-frontier bound in the actual collector's
returned `CollectedState`. Both match the complete event outcome for every
ordered mutation list, including normal replies and faults; neither takes an
additional current-count bound or successful mutation as a premise.

The host count address must match the concrete allocator/collector count
address, and the runtime heap limit must be accepted by the wrapper. These
results discharge the current-count premise at those two boundaries only.
Global propagation through initialization, failed prefixes and arbitrary
recursive interpreter callers remains open. Existing original metadata/READ
scope, mixed-GC obligations and all unchecked requirements are retained.
Work aided by Muse Spark and Codex.

## Complete image count-writer classification

[CountGlobalWrites](../wasm-interpreter-proof/SectorLispWasm/CountGlobalWrites.lean)
traverses every native body and every nested block, loop and both if branches.
`count_writers` proves that the complete current module's count-writing native
function indices are exactly `[12,16]`, the allocator and collector.
`decoded_count_writers` transports this classification through the existing
whole-module decoder equality for the exact shipped `RepairedImage.bytes`.
This checks the full module, rather than a selected body subset or raw byte
pattern. Calls are classified at their module bodies; imported host mutations
preserve globals by the preceding signed mutation proof.

This is a static write-site certificate. It does not itself prove a bound
through every machine prefix, or arbitrary host/global changes. The dynamic
invariant must still justify allocator guards, collector saved marks/frontiers
and call frames at every reachable update. The two return-boundary results
above remain partial dependencies of that full proof.
Work aided by Muse Spark and Codex.

## Signed host global frames and actual initialization

[SignedHostGlobalFrame](../wasm-interpreter-proof/SectorLispWasm/SignedHostGlobalFrame.lean)
proves `mutations_globals` and `event_globals` for every computed signed mutation
or event outcome. The entire global list is preserved, including failures after
arbitrary earlier writes and event-limit failure after event push. Neither
statement assumes a count bound, memory capacity or successful mutation.

`initialized_event_outcome_matches` derives zero count from the actual
`RepairedReader.BrowserWarmup.restored_state` constructor for every accepted
option, including heap limit zero. The host count address is the actual export
address 1; accepted-limit bounds come from the option record, without a separate
current-count premise. This is an initialization anchor, not propagation of the
count bound through every interpreter prefix.
All original READ/metadata, mixed-GC, call-frame and failure duties remain open.
Work aided by Muse Spark and Codex.

## All browser import outcome global frames

[BrowserHostGlobalFrame](../wasm-interpreter-proof/SectorLispWasm/BrowserHostGlobalFrame.lean)
exports `browser_outcome_globals` for every computed outcome of the existing
browser model, with arbitrary import index and argument list. All five typed
imports are included: read, write, event, hit and abort. Normal replies and
output/event-limit, mutation and abort faults preserve the entire globals.
Unsupported bindings or malformed arguments yield no fabricated outcome.
The event proof retains all earlier mutation writes and both fault guards;
no count bound, memory capacity or mutation-success premise is used.

This result concerns the actual computed browser model, not arbitrary external
host replies. Signed event correspondence at bounded count and actual native
call execution remain supplied by the preceding bridge. Full dynamic count,
saved-mark and call-frame induction are still required; no full interpreter
requirement is closed. Work aided by Muse Spark and Codex.

## Actual machine global-write paths

[GlobalFrameExecution](../wasm-interpreter-proof/SectorLispWasm/GlobalFrameExecution.lean)
connects the all-import frame result to real `BrowserStep` host returns and
`BrowserFaultAt` exceptions. `host_step_globals` preserves the complete globals
at a normal typed pending host call; `fault_at_globals` preserves them at a
terminal exception, without supplying a return or native resumption.

`reduce_globals` classifies every Core reduction, including label/local
contexts: globals are unchanged or exactly one existing global is replaced,
retaining its mutability. Invocation, memory writes/growth and trap-producing
operations contribute no global update. `browser_step_globals` extends this
classification to all actual browser steps; imported hosts preserve globals.

`browser_run_globals` constructs a `GlobalWrites` path for every actual finite
Core/host prefix, with an in-bounds lookup for each native global replacement.
`failed_execution_globals` constructs the same path through a full actual
host-failed execution; the terminal exception adds no global write. No capacity,
count bound, successful-source-program or future-run premise is introduced.

This is a dynamic update-path certificate, not a count bound. It does not yet
identify each reachable update with alloc12/collect16 or establish their saved
marks/frontiers, nor prove original all18 metadata/mixed-GC refinement. The
complete decoded image writer scan and returned-count bridges remain separate
dependencies for that next induction. No remaining requirement is closed.
Work aided by Muse Spark and Codex.

## Closure frames through every real execution prefix

[StoreFunctionFrames](../wasm-interpreter-proof/SectorLispWasm/StoreFunctionFrames.lean)
proves that the complete function-closure list is unchanged by every computed
browser outcome, every Core/browser step, every actual finite prefix and every
complete host-failed execution. Global/memory updates, memory growth, invocation,
nested label/local contexts, mutation/limit faults and abort are included.
No count/capacity bound or successful-source-program premise is needed.
These frames retain actual closed function bodies and their instances; no
arbitrary external reply or normal exception resumption is introduced.

## Reachable allocated native writers and instances

[ReachableNativeWriters](../wasm-interpreter-proof/SectorLispWasm/ReachableNativeWriters.lean)
checks the entire function table actually allocated from the shipped module.
`allocated_writers` gives exact count-writing native addresses `[12,16]`;
`allocated_instances` verifies that every native closure uses the actual
initialized instance. The scan traverses every nested body instruction.

`prefix_writers` and `prefix_instances` transport both facts through every
actual finite prefix starting at the actual restored constructor, for every
accepted browser option. `writing_lookup` proves that any concrete native
closure lookup with a count-writing body is at address12 or16;
`native_lookup_instance` recovers its exact initialized instance, including its
global/function address maps. The caller/code may be arbitrary in these table
facts; they do not assert that arbitrary initial code has the module's origin.

The active code/context provenance and numerical count/saved-mark invariant
still require proof. A fixed available closure table alone does not identify
the origin of every active instruction or prove allocator/collector bounds at
all intermediate states. The original all18 metadata, READ, mixed-GC, raw-alias,
full failure and initialization duties remain open. No unchecked requirement is
closed. Work aided by Muse Spark and Codex.

## Complete native direct-call graph and indirect-call site

[NativeCallerGraph](../wasm-interpreter-proof/SectorLispWasm/NativeCallerGraph.lean)
scans every nested instruction in the entire allocated closure table. The only
direct caller of collect16 is application20; allocator12 callers are exactly
pairlis14, copy15, evlis17, apply19 and read_list30. Eval22 is the only native
body containing an indirect call. All three available-body graphs persist at
every actual restored-constructor prefix, for every accepted option.

These are complete direct-call and indirect-site certificates. They do not
assert that arbitrary initial code originated in a native closure, or by
themselves rule out indirect invocation. Work aided by Muse Spark and Codex.

## Actual table frames and indirect-call trap

[StoreTableFrames](../wasm-interpreter-proof/SectorLispWasm/StoreTableFrames.lean)
preserves the entire table list through every computed host outcome, every Core
and browser step, arbitrary actual finite prefixes and full host-failed
executions. The actual restored constructor retains the allocated empty table
for every accepted option. Every allocated table/slot lookup is absent.

`prefix_stab_addr` proves that no indirect address resolves at any actual
restored-constructor prefix, for any frame. `prefix_indirect_trap` supplies the
actual Core missing-address trap step for any indirect-call instruction at that
prefix. The indirect site in Eval22 therefore cannot introduce an additional
native closure under this actual constructor/host model. No count/capacity or
caller-instance premise is introduced.

Active code/local-label/call-frame origin and numerical count/saved-mark bounds
remain open. All-prefix bounds must cover both memory.grow branches: the chosen
foundation permits failure even when growth could succeed. The original all18
metadata, READ, mixed-GC, raw-alias, full failure and initialization duties are
retained; no unchecked requirement is closed. Work aided by Muse Spark and Codex.

## Exact instances through nested execution frames

[CallFrameInstances](../wasm-interpreter-proof/SectorLispWasm/CallFrameInstances.lean)
tracks the current frame and every administrative local frame, including both
label bodies and continuations. Pure/Core reductions preserve these instances;
native invocation uses the fixed real closure table. The proofs cover arbitrary
nested label/local contexts and both permitted memory.grow branches.

Actual typed host returns preserve the complete saved context: the source
pending call is recovered through the foundation's `of_to_val` theorem, and
resumption replaces its hole with the exact returned value syntax. Every real
finite Core/host prefix therefore retains the current and nested instances.
`initialized_run_frames` supplies this result for an actual restored-constructor
call at any function index and arguments, with the caller at the initialized
instance. No callee-success, count/capacity or future-run premise is introduced.

This proves exact instance/global/function maps in every reached frame. It does
not identify the active instruction's native owner/program counter or prove
application20's saved-mark bounds. Original all18 metadata/mixed-GC/raw-alias,
full failure and initialization duties remain open. No unchecked requirement is
closed. Work aided by Muse Spark and Codex.

## Logical count updates through actual initialized frames

`ResolvedGlobalIndices.reduce_updates` classifies every real Core step: globals
are unchanged, or a single replacement uses the common current and nested
frame instance's logical-to-physical global map. `browser_updates` includes real
imported host steps, which preserve globals. Both memory.grow branches and all
label/local contexts are included.

`initialized_count_update` applies after any finite Core/host prefix from an
actual restored-constructor call. A step changing physical global slot1 must
update logical global1 through the exact initialized instance. The instance has
twelve global mappings; the proof derives the index rather than assuming it.
There is no successful-callee, count-bound, capacity-bound or future-run premise.

This establishes the mapping needed for the count invariant. Active native
instruction ownership/program counters, the updated value's numerical bound and
application20's saved mark remain to be proved. Original all18 source duties,
metadata, mixed GC and raw aliases are retained.

## Direct write provenance in actual execution scopes

`NativeScopeWrites.codeFree` tracks absence of logical count writes in the
current scope, recursively checking blocks, loops, both conditional branches and
label bodies/continuations. An administrative local frame opens a separate
scope. `simple_free` and `reduce_free` prove that actual reductions cannot
introduce a direct count write into the enclosing scope. Both memory.grow
alternatives and all Core label/local contexts are covered.

`browser_step_free` recovers the exact saved host hole before proving the same
property through typed host resumption. `browser_run_free` covers every finite
Core/host prefix. `initialized_run_free` anchors it in the actual constructor's
call syntax, without successful-callee, closure-table or numerical premises.

`LocalCountWrite` records a concrete count-changing child local-frame reduction
and its exact surrounding label contexts. `reduce_changed_local` and
`browser_changed_local` show that a count change in a free enclosing scope must
cross such a real local-frame step. `initialized_changed_local` derives this
for every actual initialized-call prefix: host outcomes preserve globals and
non-count logical updates cannot alias physical countslot1 in the common frame
map. This supplies dynamic scope evidence beyond the static body classification.

The witness identifies an actual child-frame reduction. It does not yet identify
that frame's native address/program counter, prove its saved mark's provenance,
or bound the replacement count. These obligations and all original source
requirements remain open.
