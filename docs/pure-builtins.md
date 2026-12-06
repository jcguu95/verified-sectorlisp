# Pure builtin procedure refinements

The fixed 512-byte interpreter's Apply334 ATOM, CAR, CDR, EQ, and CONS paths now have sealed remote host kernel evidence. Their complete procedure costs are 10, 14, 17, 21, and 23 instructions. The proofs derive actual argument loads, return words, stack updates, and CONS stores from the instructions. They preserve the complete caller postcondition and cover every actual undefined AF choice; CDR and EQ retain their noncanonical dispatch intervals.

`apply_pure_derivation_refines` selects the appropriate actual procedure from an AssemblyLisp.Apply derivation for these pure builtin kinds. These five leaf procedures require no recursive machine hypothesis. The 25-module packet contains 83 audited declarations. `scripts/verify-pure-builtins.py` binds each declaration to current source and import hashes, clean committed receipts, and immutable archives; it performs no local Lean execution.

READ, PRINT, and named resolve are separate cases. The full Eval/Evlis/Evcon/Apply mutual machine theorem, serviced world correspondence, boot reachability, reader, printer, and physical BIOS/hardware refinement remain open. The original Lisp PRINT NIL rule remains unchanged, including the already verified initialized-model mismatch. The general evaluator composition theorems continue to require genuine recursive machine hypotheses.
