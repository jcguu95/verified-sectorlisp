# Actual require history before a caller count write

Five modules add13 audited entries that derive require's nonzero argument from
an actual projected continuation to the same caller's count-write source.
M6/M7/H07 and all33 original leaves remain open.

[CallerOpcodeExit](../wasm-interpreter-proof/SectorLispWasm/CallerOpcodeExit.lean)
locates a nonconstant caller opcode through labels only. A nested local child
cannot witness that source. Every supplied projected history from an active
child to such an endpoint contains the real child completion record, actual
parent/child prefixes and remaining suffix. A trapped completion cannot reach
the endpoint; a zero-result child therefore has an actual empty return. This
generalizes the existing collector-specific exit argument without treating a
nested child's setGlobal as the caller's own write.

[RequireCountReturn](../wasm-interpreter-proof/SectorLispWasm/RequireCountReturn.lean)
starts at actual call5 with its three arguments and the actual closure/binding.
The SAME supplied records must contain the real call resolution, native require
entry and empty child return before this caller exposes setGlobal1. Exact
BrowserSteps, projections, parent/child prefixes, return embedding and suffix
are retained. Normal completion is derived; no future child-success premise
is introduced. The endpoint identifies the current source opcode, without
assuming the later global write itself succeeds.

[RequireZeroBarrier](../wasm-interpreter-proof/SectorLispWasm/RequireZeroBarrier.lean)
inverts each of the eight actual Core steps of zero require: read0, eqz, taken
if, block creation, read1, read2, call resolution and abort host invocation.
The actual parent records and arbitrary passive tail are preserved. The
resulting abort4 has no browser reply under the precise existing host contract,
and Core cannot reduce its pending host value. Thus zero require cannot expose
the same caller's count write. Qualified determinism is used only at these
concrete nongrow/nontrap steps; other execution prefixes keep all outcomes.

[RequireGuardValue](../wasm-interpreter-proof/SectorLispWasm/RequireGuardValue.lean)
combines the actual returned history with the zero barrier. A typed require call
whose supplied continuation reaches the caller-owned setGlobal1 source has
`ok ≠ 0`. The require and abort closure/binding lookups remain explicit at this
primitive phase, including the exact abort4 browser contract.

[AllocGuardCount](../wasm-interpreter-proof/SectorLispWasm/AllocGuardCount.lean)
connects alloc's supplied actual unsigned comparison to its exact call5
continuation. That SAME continuation to the caller-owned count-write source
derives `index.toNat < limit.toNat`, exact nonwrapping `index + 1`, and strict
increase, using the previous
[count arithmetic](wasm-unsigned-count-arithmetic.md). Nonzero, room, an
initial_count bound and successful future allocation are not supplied premises.
The comparison's actual store/frame are also identified. A later add operand
still needs to be connected to this saved local2 index through the actual alloc
tail; this increment does not yet establish that connection or count-write
invariants through copy and collect.

Actual decoded
[GuardBody](../wasm-interpreter-proof/SectorLispWasm/GuardBody.lean),
[AllocBody](../wasm-interpreter-proof/SectorLispWasm/AllocBody.lean), browser
[HostModel](../wasm-interpreter-proof/SectorLispWasm/HostModel.lean), and
[WAT](../sLispCompiler/browser-interpreter/interpreter.wat) require/tick/alloc
were read. The modules, current root and
[public audit](../wasm-interpreter-proof/Audit/RequireGuardHistory.lean) pass
existing official OD Lean4.36.0 with unchanged pins, exact source/output hashes,
no errors/warnings/sorry and standard axioms only. Failed variants and their
receipts are preserved privately. Previous240 related public entries remain
source-unchanged and were not rerun; the cumulative set is253.

Next identify the same saved index at the caller's actual add/write, derive
copy-phase count order and combine it with the verified
[active mark chronology](wasm-active-mark-origins.md). Numerical nested mark
order and collector mark/base bounds remain unproved. Arbitrary initial_count,
frozen READ versus ReadFields, older metadata/raw PRINT aliases, all18 source
cases and all allowed mixed-GC/success/failure/host outcomes stay in scope.
Source support, formal verification, branch delivery and upstream acceptance
remain separate. Native Goal/status/model, UNKNOWN handles, main and personal
CI remain unchanged.

This work was aided by Muse Spark and Codex.
