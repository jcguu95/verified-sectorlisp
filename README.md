# Sector Lisp Prover

A Lean 4 experiment connecting Sector Lisp heap behavior to Lisp semantics.
The first milestone focuses on copying GC and the observable sharing boundary.
See [findings and theorem scope](docs/first-stage.md).

- Upstream is pinned at `162c845c1dc3d0ac445951b6ef5af9f660682143`.
- `SectorLisp/GC.lean`: representation, frame, copying preservation and relocation.
- `SectorLisp/Copy.lean`: executable copier and a sharing counterexample.
- `SectorLisp/Resources.lean`: sufficient fuel and an unfolded-tree allocation bound.
- `tests/gc_probe.c`: probes against the unmodified upstream C reference.
- `evidence/`: logs, source-bound remote host receipts and artifact evidence.

Lean checks must run on remote host, never on the local Mac. This project has no Mathlib
or other package dependency. The toolchain is Lean `4.35.0-rc3`; runtime archive
and compiler pins are recorded in `scripts/prepare-runtime.sh`. The compiler
launcher sets the complete environment and checks its compiler binary hash.
Follow `the remote verification setup`; see [remote host notes](docs/remote-notes.md).

After syncing a genuine committed checkout and preparing its pinned runtime:

```sh
the remote verification setup compute submit --session slispprover-01a247da \
  --job-id UNIQUE_ID --project /path/to/verification \
  --kind lean --work-class research -- \
  /path/to/verification \
  -o .lake/build/lib/lean/SectorLisp/GC.olean SectorLisp/GC.lean
```

Compile GC before Copy. Use a new job ID for changed inputs. Collect status,
log and receipt using `python3 scripts/retired-run-helper UNIQUE_ID` on the Mac; this
only controls remote host and never executes Lean locally. Pull the artifact with
`remote-runner connect pull --job-id UNIQUE_ID` to verify the receipt's artifact hash.

The C observation probe can be run with `scripts/check-c.sh`. It uses the
upstream K&R C definitions, so the compiler emits deprecated-prototype warnings.
No claim of C memory safety or 8086 binary verification has been established.

The [Lean server experiment](docs/lean-server.md) demonstrates goal lookup,
in-memory proof edits and diagnostics in one remote server process. Submit
`/usr/bin/python3.9 scripts/lsp_probe.py` using `remote-runner compute --kind python`;
this is remote computation even though Python controls the protocol.
