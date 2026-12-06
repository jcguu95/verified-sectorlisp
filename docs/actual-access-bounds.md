# Actual collector, move and word access bounds

The cumulative evaluator meter records the actual scratch counter and never
subtracts reclaimed space. This layer uses that frontier to bound concrete
operations, retaining the original finite-run partial-correctness scope.
Conservative tree-size/fuel conditions remain available for GC totality.

`GcActualBounds` strengthens integer and RAM checking from a bound on the
unfolded tree to the completed execution's actual scratch frontier. Each child
counter lies above the final scratch counter. From the valid source encoding,
old-region closure and bounded atoms, the proof derives every recursive input,
address addition, predecrement, stored value and adjusted return pointer. Both
recursive orders may be chosen independently at every copied node.

`MoveEvents` records the exact descending reads, writes and updated memory,
including overlapping source/destination intervals. Its trace erases to the
existing move and original while-loop guard. Source-value bounds plus the
interval bounds derive signed 32-bit event values/addresses and every RAM access.
The source-value contract must be proved from collection rather than supplied
as an assumed collector postcondition.

`GcMoveChecks` derives this contract from actual GC. Validity, chronological
fields, region closure, staging and global atom bounds imply that every scratch
word contains a bounded encoded final-layout pointer. The complete metered
collector/move theorem derives checked GC and move traces, bounded event values,
RAM access bounds, and exact move counters from the input heap and the call's
allocation charge. It assumes no post-GC staging or move-value safety result.

`WordAccessBounds` derives checked Field loads and Cons stores from live encoded
pointers, complete input layout, bounded heap atoms and the available cell count.
`MeterBudgets` propagates residual capacity through sequential calls using proved
frontier bounds, rather than assuming each intermediate state is already safe.
Every recorded evaluator counter also fits the declared signed integer range.

## Remaining whole-execution obligations

The next induction must assemble these local checks into the complete event and
scalar trace of all eighteen evaluator rules, including Assoc, Pairlis and object
BuildTree. Each concrete execution must carry its own resource trace and charge.
The current frontier theorem alone does not certify every evaluator read or
comparison. Character reader/printer, symbol-table capacity/strings, protected
memory, actual compiler frames and fixed 8086 stack/BIOS/boot transitions remain
separate open obligations. Atom-code bounds do not assert legal interned symbols.
Exact encoded root equality and cons address EQ remain distinct from tree values.

## Accepted remote host evidence

The five modules passed `gc-actual-bounds-r1-v1`, `move-events-r1-v2`,
`word-access-bounds-r1-v2`, `gc-move-checks-r1-v2` and `meter-budgets-r1-v2`.
All Lean checks ran on remote host. The combined `actual-access-audit-r1-v1` check
prints 166 selected project declarations; the six accepted logs contain 189
declaration dependency records. Only Lean's standard `propext`,
`Classical.choice` and `Quot.sound` are allowed by the recorded audit. Failed
attempts are retained separately and are excluded from accepted evidence.

Receipt-verified artifacts and an immutable source bundle at audit input commit
`5df8a90cc7b73bccbb7d34d86d965b8ee3a72dba`, full receipts/logs,
structured axiom checks, source/import snapshots and the verification report
are retained under `evidence/actual-access-*` and
`.lake/checkpoints/actual-access/`. The report keeps the complete evaluator
event/scalar/stack certificate, symbol/character I/O and fixed binary unverified.
