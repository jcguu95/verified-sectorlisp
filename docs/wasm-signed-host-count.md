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
