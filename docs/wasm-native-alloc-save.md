# Actual native allocation entry and saved count history

Four modules add9 audited entries extracting the real tick return, count read
and local2 save from the SAME supplied native12 projected history. No separate
initial body, slot/global presence or future-return premise is needed by the
entry theorem. M6/M7/H07 and all33 original leaves remain open.

[AllocEntryOrigins](../wasm-interpreter-proof/SectorLispWasm/AllocEntryOrigins.lean)
checks the allocated alloc12 closure and inverts every actual NativeEntry into
its initialized instance, four-local frame, one-result arity and exact decoded
body. The argument count and frame length come from the actual invocation.
The original application20 entry theorem remains unchanged.

[NativeVoidCallReturn](../wasm-interpreter-proof/SectorLispWasm/NativeVoidCallReturn.lean)
generalizes the existing require-return argument to zero-result native calls.
Every supplied projected continuation from an actual call to a caller-owned
setGlobal1 source contains the actual resolution, native child entry and empty
return. Actual parent/child prefixes, completion projection, return embedding
and remaining records are preserved. Closure, binding and input length remain
explicit at this generic primitive. The endpoint cannot be a nested child's
write; labels-only caller ownership excludes that confusion.

[ActualGlobalRead](../wasm-interpreter-proof/SectorLispWasm/ActualGlobalRead.lean)
derives the physical mapping, original global and returned value from a real
logical lookup. An actual labeled browser global1 read returns that exact value
with unchanged store/frame/world. No identity map or initial global-presence
premise is introduced.

[AllocSaveHistory](../wasm-interpreter-proof/SectorLispWasm/AllocSaveHistory.lean)
uses the actual allocated tick6 closure and exact decoded body split. Its
entry theorem starts at a real allocated native12 entry and the SAME projected
history to a caller-owned count-write source. Tick must return; the actual
subsequent global1 read and setLocal2 must occur. Their steps/projections,
chronological record split, actual tick prefix, saved configuration and
remaining suffix are conclusions. Actual save supplies the slot bound, and
[local2 preservation](wasm-saved-count-write.md) retains the read value at the
endpoint across every supplied actual alloc-tail prefix. The physical variant
identifies the real global at that read and saves exactly its value.

This is the global at the initial read after tick. The theorem does not identify
the later write's old global with it, derive all intermediate comparison/read/
add/write phase witnesses, or connect an arbitrary outer journal's current
count-write scope to this native12 origin automatically. Those associations,
copy-phase count order and numerical nested mark/reset bounds remain open.
There is no general heap-count monotonicity result across collect.

Four modules/current root/public
[audit](../wasm-interpreter-proof/Audit/AllocSaveHistory.lean) are checked on OD
with existing official Lean4.36.0 and unchanged pins. Six exact source/output
pairs,9 new entries and standard axioms are required. Previous274 related
entries are source-unchanged and not rerun; the cumulative set is283. Actual
AllocBody, GuardBody, allocated closure and invocation semantics were read;
source support, formal verification, branch delivery and upstream acceptance
remain separate.

Arbitrary initial_count, frozen READ versus ReadFields, older metadata/raw
PRINT aliases, all18 source cases and all allowed mixed-GC, success, failure
and host outcomes remain in scope. Native Goal/status/model, UNKNOWN handles,
main and personal CI remain unchanged.

This work was aided by Muse Spark and Codex.
