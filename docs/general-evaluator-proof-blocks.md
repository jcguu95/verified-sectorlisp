# General evaluator proof blocks

The sealed proof chain includes actual finite Assoc, NIL/symbol/QUOTE machine base cases, the lambda/Pairlis/EvCadr body entry, and complete caller/return contracts. A counted lookup has k misses, consumes 4k+8 instructions at Assoc entry and 4k+11 at symbol Eval entry, for every admitted TEST AF and every observed trace of that budget.

The structural Assembly Eval/Evlis/Evcon/Apply heap, atom-code and event-world invariants are kernel checked. Their READ/PRINT heap, atom and world laws are explicit pending implementation obligations. Logical OldPtr liveness alone does not supply word bounds, symbol membership, contiguous Intern layout or stack/heap capacity; the representation bridges retain these separate conditions.

Assuming a recursive body machine theorem, anonymous procedure composition joins the actual prefix to that theorem. Its body hypothesis and common budget are explicit; this does not prove the full mutual machine induction. General Evlis/Evcon/application paths, concrete reader/printer and firmware execution, dynamic symbol layout, boot reachability and full binary/hardware refinement remain open. The retained C PRINT NIL rule and the verified assembly result discrepancy remain unchanged.

`scripts/verify-general-evaluator-blocks.py` binds these 24 modules to their clean committed source, transitive imports, standard axioms, remote host receipts and archived artifacts. No local Lean is run.

RuntimeWorldBridge recovers ordinary RuntimeCore execution from actual architecture traces with proved ordinary-prefix decode coverage, then produces an empty-event world trace. EvalNilWorld discharges this concretely for every actual NIL TEST/JZ/RET trace: its real CPU steps, unchanged world, original caller frame and Lisp NIL result are coupled without primitive-world assumptions.
