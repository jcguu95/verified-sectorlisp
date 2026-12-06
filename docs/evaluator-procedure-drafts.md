# Actual evaluator procedure proof sources

The frozen r57 source plan contributes 87 new modules with 407 requested axiom audits. Their exact origin and committed source hashes are recorded in `evidence/evaluator-procedure-source-integration-r57.json`; the original plan is retained separately. These sources are integrated for serial remote host checking and are not yet kernel-verified. The 77 previously checked dependency modules retain their original proof sources and receipt-bound artifacts.

The drafts cover actual Assoc and iterative Pairlis traces, fixed NIL/QUOTE/COND/application dispatch, Evlis and Apply setup/return paths, primitive ATOM/CAR/CDR/EQ paths, caller and symbol byte frames, and the actual application GC continuation. Procedure rules preserve physical word reads, exact encoded pointer identity, raw BP, explicit flag choices and actual saved return words. Conditional composition helpers require a genuinely established callee proof; they do not establish the pending simultaneous evaluator induction by assuming a desired callee result.

Every new module has an exact transitive import case in `scripts/lean`. Successful remote host jobs must bind clean committed source, imported artifact hashes, complete logs and standard-axiom audits to immutable checkpoints. Failed attempts are retained and fixes use distinct job versions.

Complete recursive evaluator correctness, concrete READ/PRINT traces, selected BIOS implementation obligations, boot entry conditions, dynamic reachable control flow and the full fixed-binary theorem remain open. These drafts and their source-import metadata do not constitute completion of those obligations.
