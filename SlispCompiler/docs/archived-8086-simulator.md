# Archived 8086 simulator experiment

The 8086 simulator is frozen while another project extends the instruction
semantics. It supports the instruction subset used by this compiler/runtime;
full 8086 ISA coverage is unfinished. The current task is a direct Sector Lisp
interpreter in Lean, with no compiler or CPU simulator in its execution path.

The tested simulator source is `ec8e8732dc30b0cd89940f66caa17d77771c3892`.
remote host job `interpreter-check-r4` passed; its receipt, complete log, reports and
SHA-verified archive are saved in `evidence/`. The archive SHA-256 is
`f366bd6301fb1d1e5e19c0097c44454c2203576f715d69a64503c0203d5f088d`.
`evidence/interpreter-verification.json` records 776 verified snapshots,
20 source hashes and 382 unchanged dependency hashes. Results remain
tested-not-proved.

`SlispCompiler/X86Interpreter.lean`, `X86Main.lean`, `X86Tests.lean` and
`scripts/interpreter-check.py` retain the implementation and checks. The exact
workflow and supported context remain in `docs/lean-interpreter.md`.
The Git tag `archive/8086-runtime-simulator-20261210` marks the archive commit.
No further ISA expansion is part of the direct Sector Lisp interpreter task.
