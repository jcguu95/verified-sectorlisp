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
