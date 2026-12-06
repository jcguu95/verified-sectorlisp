# Intern and named resolver procedure refinements

The complete Intern189 procedure now has sealed remote host kernel proofs for both existing and missing names. Actual PUSH, preparation, finite ordered search, matching POP/RET, sequential REP copy, and missing-name table append supply the returned symbol offset and full heap/atomic/cache/token/table/caller postcondition. The proofs preserve first-match order, including duplicate spellings, and cover every actual AF choice. Comparison CX is a loop count; the real saved CX word restores the heap frontier on return. BP cache follows the actual updated comparison count.

Appending requires explicit bounds, separation from saved stack slots and the original next-empty zero byte. These resources are required only for missing names. The REP instruction does not invent a zero at the new frontier. Runtime code protection uses the actual 471-byte prefix; high scratch tokens retain full 16-bit offsets.

Named Apply334 performs actual high-symbol dispatch, saves arguments, calls finite Assoc, restores arguments, and returns to resolved Apply334 in 4*misses+15 steps. Complete named Apply composition requires a genuinely established recursive Apply machine hypothesis with its stated budget. The five resolver modules and 22 Intern modules have 77 audited declarations, receipt-bound by `scripts/verify-intern-resolve.py` without local Lean execution.

GetToken, list reading, complete READ/PRINT, the full evaluator mutual machine theorem, boot reachability and physical BIOS/hardware refinement remain open. The original Lisp PRINT NIL rule and the verified initialized-model mismatch remain unchanged.
