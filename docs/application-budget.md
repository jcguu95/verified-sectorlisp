# Exact GC budgets and application procedure

Eight modules and 18 audit declarations are verified on remote host, with a provenance audit covering 192 fresh modules. The recursive car-first copier takes `4 + 23 * allocatedCells` instructions. The actual collection call and move take `16 + 23 * allocatedCells`; the Eval GC padding and collection take `23 + 23 * allocatedCells`. These budgets are derived from the actual instructions and successful functional copy, with the original heap, stack, capacity and caller-frame contracts.

The complete general application path starts at Eval offset 409, executes the ten-instruction dispatch, Evlis and Apply calls, actual GC and return to the original caller. Its budget is `40 + evlisSteps + applySteps + 23 * allocatedCells`. Every admitted actual trace of that budget has the established caller post and an actual-derived assembly application result. The theorem assumes genuine recursive Evlis and Apply machine theorems with their stated common budgets; it does not establish the complete mutual evaluator.

The functional car-first copy determines the compact result. No determinism theorem for the logical relation's alternative car-first and cdr-first allocation orders is assumed. General primitive I/O, firmware cost and world conformance, boot/reader reachability and hardware correctness remain open. The retained C/Lisp PRINT NIL rule and the verified assembly discrepancy remain unchanged.

Run `python3 scripts/verify-rep-closure.py` and then `python3 scripts/verify-application-budget.py` to regenerate the receipt-bound report. Local Python checks provenance; Lean runs only on remote host.
