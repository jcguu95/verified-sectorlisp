# Reproduce the browser interpreter tests

Use an existing Node.js 16 and Python 3.9 environment. Run the restore commands
from the repository root. The browser tests use the shipped runtime and sealed
test data; they do not need Lean or a Wasm toolchain.

## Restore all three public inputs

Get `evidence-cleanup-backup.tar.gz` from the
[verification release](https://github.com/jcguu95/verified-sectorlisp/releases/tag/verification-archive-before-slim-20261225)
and place it in the repository root. Verify the release archive, then restore
all three members at their recorded relative paths:

```sh
printf '%s  %s\n' 2ef9d3a5e476468c2fd2f546ddaff3f87249b9a8a493592ea34bc783e056e3ed evidence-cleanup-backup.tar.gz | sha256sum -c -
tar -xzf evidence-cleanup-backup.tar.gz \
  sLispInterpreter/evidence/split-validation-artifacts.tar.gz \
  sLispCompiler/evidence/wasm-acceptance-01-artifacts.tar.gz \
  wasm-interpreter-proof/evidence/legacy-interpreter-4612.wasm
sha256sum -c <<'SHA256'
11866fa08ba1fcf341e4f9b3afca690997b13b6b789a5cc3143b46adcee4cccc  sLispInterpreter/evidence/split-validation-artifacts.tar.gz
82716dd1fdad830b7fabeca38cd37b2946ca49c1e1c2203dab20d867e61ab49f  sLispCompiler/evidence/wasm-acceptance-01-artifacts.tar.gz
6e3d86aba16af51a2e5a4eee682f5c95b6d51da5c941f755a6473e1dadf63919  wasm-interpreter-proof/evidence/legacy-interpreter-4612.wasm
SHA256
```

The compiler acceptance archive supplies the browser builder's sealed base
module and corpus. The source-interpreter archive is also a compiler Wasm test
input. The separate 4,612-byte legacy module is the guard regression's negative
control. `test-guard-repair.js` reads it at
`../../wasm-interpreter-proof/evidence/legacy-interpreter-4612.wasm` relative to
the browser directory. Restore that file even when running only browser tests.

## Build and run the browser suite

```sh
cd sLispCompiler/browser-interpreter
mkdir -p evidence
/usr/bin/python3.9 build.py --archive ../evidence/wasm-acceptance-01-artifacts.tar.gz
/usr/bin/python3.9 test-corpus.py --archive ../evidence/wasm-acceptance-01-artifacts.tar.gz
/usr/bin/python3.9 package.py
printf '%s  %s\n' 2fca2f930861acf87e53770812472554bfa756c199e4ef1effc7aa278ac35f37 interpreter.wasm | sha256sum -c -
node test.js
node test-extra.js
node test-initial-names.js
node test-ui.js
node test-examples.js
node test-guard-repair.js
```

Each command must complete successfully. Keep its output and generated reports
for that run. These commands rebuild and test the current source; the historical
release inputs do not themselves establish a new passing test result.

## What the guard regression checks

Both modules receive the same explicitly seeded memory from the source
counterexample. The legacy module must report `no COND clause selected`.
The candidate must return `0` with no error, exactly four evaluation steps,
and empty output and event lists. The test saves both cases to
`evidence/guard-repair-regression.json`.

This is a seeded-memory regression. It does not claim that this state is
reachable from the browser's normal initial state. A missing legacy input stops
the test before these assertions run; restore the pinned input before retrying.

The Node UI tests use a DOM shim. Actual browser rendering and interaction
require their own browser checks.

Work aided by Muse Spark and Codex.
