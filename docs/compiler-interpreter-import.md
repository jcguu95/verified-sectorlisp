# Compiler and interpreter integration

The original repository `/home/runner/projects/sLispCompiler` is retained
unchanged at `df2754825c17f6d3752f01e618cb147a98831be4`. All its 36 commits are
ancestors of the combined repository's preserved-tree merge `242eecb6`.
The source and semantics histories originally had no common ancestor.

Fetching brings the source commits into the semantics repository's object
database; it does not itself merge their histories. Prefix relocation commit
`1506d263` has the original source HEAD as its parent and puts that exact tree
under `sLispCompiler/`. The integration worktree then ran:

```sh
git merge --no-ff --no-commit --allow-unrelated-histories import/slispcompiler-prefixed-df27548
```

The resulting merge `242eecb6` has parents `ffc26508` (semantics) and
`1506d263` (prefixed source). `--allow-unrelated-histories` permits the absent
merge base; `--no-ff` requests a merge commit. No single common ancestor is
required. Existing semantics files retain their original paths and bytes.
At that merge, `242eecb6:sLispCompiler` equals the complete original source tree
`7f742ab1726fcb9f055af6b1f03cbae89a828d6a`. This is a subtree, not a submodule.

## Separate Lean projects

Commit `a66e2427` subsequently moves the direct interpreter into its own package:

```text
sector-lisp-prover/
├── SectorLisp/          active semantics
├── sLispCompiler/      Lean-to-8086 compiler and archived CPU experiment
└── sLispInterpreter/   direct Sector Lisp interpreter in Lean
```

Both packages have independent Lake configurations, launchers, pinned model
snapshots, fixtures and remote host helpers. Runtime Lean files and the 382 pinned model
files in each package remain byte-identical to the original source repository.
The root semantics Lake project is unchanged. Concurrent semantics commits
are retained when the integration branch is brought back to main.

The partial Lean 8086 simulator remains archived; the direct source interpreter
does not use it. No sector-size restriction is imposed on either project.

## Independent package validation

All Lean compute runs on the prepared task-owned remote host session, not locally or
in the semantics verification owner's workspace. From the respective packages:

```sh
# cd sLispCompiler; replace these historical IDs with fresh IDs to rerun
python3 scripts/sync-run.py split-compiler-baseline-r1 --emulator-only
python3 scripts/sync-run.py split-compiler-fuzz-r1 --fuzz-only
# cd ../sLispInterpreter; replace this historical ID to rerun
python3 scripts/sync-run.py split-interpreter-r1 --source-only
```

The helper exports an exact package tree as a genuine Git commit linked to
retained source ancestor `7d47349`, already present in the prepared remote host checkout.
Its commit message records the combined-repository revision, package path and
tree hash; the remote host receipt binds the exported commit. This avoids transferring
unrelated semantics history. Recorded exports are:

| Check | Canonical revision | remote host package revision | Result |
| --- | --- | --- | --- |
| Compiler baseline | `a66e2427` | `9a3ba3e9` | 128 independent cases, 256 model checks, 5 capacity cases |
| Compiler generated | `651eb9d0` | `7d8096c2` | 636 cases, 502 distinct source/input pairs |
| Direct interpreter | `a66e2427` | `a130faf8` | 780 snapshots, 41 units, 40 semantic branches, 24 CLI/interactive cases |

The independent oracle is Unicorn 2.1.4 in 16-bit mode executing the pinned
original Sector Lisp evaluator. Both package READMEs describe the execution
context, observations, commands and collected evidence:
[compiler](../sLispCompiler/README.md),
[interpreter](../sLispInterpreter/README.md).
These are finite tests under the stated context, not correctness theorems.

Downloaded archives are checked against SHA-256 observed on remote host. Local data
verifiers bind reports to successful receipts, compare tested/current source
hashes and verify model and image/snapshot hashes. The receipts do not register
an artifact path, so this is explicit hash/report verification rather than
receipt-registered artifact verification. No Lean executes during these local
checks. Integration identities are recorded in
[`evidence/compiler-interpreter-import.json`](../evidence/compiler-interpreter-import.json).

Historical evidence retains the original repository-root layout. To recheck it,
create an original-source worktree from the preserved Git history:

```sh
git worktree add --detach ../slispcompiler-historical-recheck df2754825c17f6d3752f01e618cb147a98831be4
```
