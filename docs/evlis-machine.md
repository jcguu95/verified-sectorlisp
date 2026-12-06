# Actual Evlis call and return proof blocks

Fourteen modules and 53 audit declarations are verified by Lean on remote host, with clean committed sources, fresh imported artifacts, receipt-bound archives, and only the allowed standard axioms. Local Python verifies provenance; it does not run Lean.

The nonempty path follows the fixed bytes from TEST/JZ at 223 through the head Eval CALL, the remainder Evlis CALL, POP and six Cons instructions, and the original caller RET. Saved tail, saved head and return words 234 and 239 follow from actual stack stores and caller byte frames. The allocated cell follows from the actual heap stores. All admitted TEST auxiliary choices and all actual traces of the specified budget satisfy the same caller post.

Assuming genuinely proved recursive head Eval and tail Evlis machine theorems with their stated common budgets, the complete nonempty composition takes `headSteps + tailSteps + 15` instructions. These two recursive hypotheses are still obligations for the final mutual machine induction. Output atomic field addresses must remain below the stack floor; pointer child liveness alone does not establish this condition. Capacity and stack resources remain explicit.

The NIL case is a complete four-instruction base case. It couples actual ordinary CPU execution, empty BIOS events and unchanged world, the assembly NIL semantic rule, actual caller return and full procedure post. It needs neither recursive machine hypotheses nor a primitive world law.

This checkpoint does not establish the full mutual evaluator, READ/PRINT implementation, boot/reader reachability, physical BIOS, binary or hardware correctness. The retained C/Lisp PRINT NIL rule and the separately verified assembly result discrepancy remain unchanged.

Run `python3 scripts/verify-rep-closure.py` and then `python3 scripts/verify-evlis-machine.py` to check the archived provenance and regenerate the scoped report.
