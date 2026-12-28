# Unsigned allocation and collector count arithmetic

Ten audited theorems in
[UnsignedCountArithmetic](../wasm-interpreter-proof/SectorLispWasm/UnsignedCountArithmetic.lean)
provide operation-level prerequisites for M6/M7. Numerical active-mark order,
M6, M7 and H07 remain open.

The decoded alloc checks unsigned `index < heap_limit` before writing
`index + 1`. `guard_nonzero_iff` identifies its nonzero comparison result with
the natural unsigned inequality. `comparison_step` determines the exact result
of every supplied actual comparison reduction, including an arbitrary passive
tail. `comparison_nonzero` obtains the inequality when that actual result is
nonzero. This premise stays explicit: the theorem does not yet derive a normal
require return from an observed later count write.

For any i32 limit, the inequality implies `(index + 1).toNat = index.toNat + 1`
and a strict increase. `increment_step` binds this result to every supplied
actual add reduction, with unchanged store/frame and exact result syntax.
Its passive tail may contain the following setGlobal. No constructor limit,
initial_count bound, future allocation success or subsequent global write is
assumed. This count fact does not establish physical address bounds.

Collector arithmetic stays conditional on `mark.toNat ≤ base.toNat` and
`base.toNat ≤ newCount.toNat`. `collect_nowrap` derives exact subtraction,
exact reset addition and `mark.toNat ≤ reset.toNat ≤ newCount.toNat`.
`collect_subtract_step` and `collect_reset_step` determine these results for
the corresponding actual reductions with arbitrary passive tails. The order
premises still require proof from the original history; collect may lower
heap_count. No global monotonicity is asserted.

Two kernel-checked fragment identities bind alloc's increment/count-write and
collect's reset/count-write to their decoded bodies. The actual
[WAT](../sLispCompiler/browser-interpreter/interpreter.wat) alloc63–74 and
collect120–133, decoded
[AllocBody](../wasm-interpreter-proof/SectorLispWasm/AllocBody.lean) and
[CollectBody](../wasm-interpreter-proof/SectorLispWasm/CollectBody.lean), and
pinned unsigned-operation semantics were read. Qualified reduction determinism
excludes growth/trap alternatives only for these concrete arithmetic opcodes;
it restricts no growth outcomes elsewhere.

The module, current root and
[public audit](../wasm-interpreter-proof/Audit/UnsignedCountArithmetic.lean)
are verified on OD with existing official Lean4.36.0 and unchanged pins. Exact
source/output hashes and both accepted variants are preserved privately.
Strict verification requires no errors, warnings or sorry and only standard
axioms. The previous230 related public entries are unchanged; these ten bring
the cumulative set to240.

Next connect an actual require return to the same caller-owned alloc count
write, derive copy-phase order through the same parent records, and combine
those facts with the verified
[active mark chronology](wasm-active-mark-origins.md). Arbitrary initial_count,
frozen READ versus ReadFields, older metadata/raw PRINT aliases, all18 source
cases and all allowed mixed-GC/success/failure/host outcomes remain in scope.
Source support, formal verification, branch delivery and upstream acceptance
remain separate. UNKNOWN handles, main, native Goal/status/model and personal
CI remain unchanged.

This work was aided by Muse Spark and Codex.
