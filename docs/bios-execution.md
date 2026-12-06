# CPU execution and external event bridge

`BiosExecution` records ordinary RuntimeCore instructions and complete BIOS call chunks. Each chunk requires the actual INT decode and valid saved FLAGS image, an actual firmware instruction trace, an actual IRET decode, and a compatible service event. Erasing annotations yields ArchitectureCore.Steps with the same instruction count; folding events yields the final external world.

`EvalPrintEqBiosExecution` instantiates this relation for the already verified initialized `(PRINT (QUOTE EQ))` fixture: 108 ordinary instructions and two actual INT/identity-handler/IRET chunks form one 112-instruction execution. The events are E then Q, each with page 0 and color 2. The result remains AX 0x0E00; the retained C/Lisp PRINT NIL rule has not changed.

This verifies the connected CPU/world example in the explicit identity-handler model. Boot/reader reachability, arbitrary firmware, physical rendering, general evaluator IO refinement, and the full binary/hardware goal remain open. Kernel receipts, source closures and artifact hashes are bound by `scripts/verify-bios-execution.py`; no local Lean execution is used.
