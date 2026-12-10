# Preserved compiler and interpreter import

The complete `sLispCompiler/` tree is imported from source commit
`df2754825c17f6d3752f01e618cb147a98831be4`. The original source history is
retained through a single prefix relocation commit followed by a `--no-ff`
merge with unrelated histories allowed. This directory is a Git subtree, not
a submodule. Its tree is identical to the original source tree.

Existing semantics files and the root Lake project are unchanged. The package
retains its own Lake configuration, pinned model snapshot, compiler, direct
Sector Lisp interpreter, tests, and historical evidence. It is not rebound to
new semantics or added to the root Lake target by this import. The compiler's
8086 simulator experiment remains archived.

The direct source interpreter previously passed remote host job `source-interpreter-r6`
at `7d47349`: 128 full fixtures, 636 generated cases, 16 reader boundaries,
41 units, 40 semantic branches, and 24 CLI/interactive checks. See
[the retained README](../sLispCompiler/README.md) and
[verified source evidence](../sLispCompiler/evidence/source-verification.json).
These are earlier tested-not-proved results; this Git import performs no new
Lean compute and claims no new semantic correctness theorem.

Historical orchestration assumes the package's Git tree is at repository root.
To reproduce it from this combined repository, use an original-source worktree:

```sh
# Run from the sector-lisp-prover repository; choose an unused worktree path.
git worktree add --detach ../slispcompiler-recheck df2754825c17f6d3752f01e618cb147a98831be4
cd ../slispcompiler-recheck
python3 scripts/sync-run.py source-recheck-fresh-id --source-only
```

All Lean execution stays on a prepared remote host session. The original separate
`/home/runner/projects/sLispCompiler` repository is also retained.
The source's 36 commits remain accessible, including its tested revisions and
archive tag target. Git-level integration identities are recorded in
[`evidence/compiler-interpreter-import.json`](../evidence/compiler-interpreter-import.json).

## Separate compiler and interpreter projects

After the preserved-tree merge `242eecb6`, a separate commit moves the direct
interpreter into `sLispInterpreter/`. The compiler stays in `sLispCompiler/`.
Both have their own Lake targets, launchers, pinned snapshots, fixtures and
remote host orchestration. Compiler/interpreter Lean implementation files remain byte
identical to the imported original. The root semantics Lake project is unchanged.

```text
sector-lisp-prover/
├── SectorLisp/          active semantics
├── sLispCompiler/      compiler and archived CPU experiment
└── sLispInterpreter/   direct Lean Lisp interpreter
```

Package helpers export exact package trees as genuine Git commits linked to the
retained source ancestor, avoiding transfers of unrelated semantics history.
Their commit messages record the canonical repository revision and package tree
hash; the remote host receipt binds the exported package commit. The original complete
tree is still available at `242eecb6:sLispCompiler`, and all 36 source commits
remain in the combined history.

Run separate checks with fresh job IDs from their respective directories:

```sh
# sLispCompiler
python3 scripts/sync-run.py compiler-baseline-fresh --emulator-only
python3 scripts/sync-run.py compiler-fuzz-fresh --fuzz-only
# sLispInterpreter
python3 scripts/sync-run.py interpreter-fresh --source-only
```

All Lean compute stays in a prepared remote host checkout containing original source
ancestor `7d47349`. The package's own pinned launcher and import closure are
used, and the root semantics project is not rebuilt by these commands.
