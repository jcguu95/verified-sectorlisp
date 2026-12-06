# Sector Lisp Prover

A Lean 4 experiment connecting Sector Lisp heap behavior to Lisp semantics.
The first milestone focuses on copying GC and the observable sharing boundary.
See [findings and theorem scope](docs/first-stage.md).
The current continuation is recorded in [the verification plan](docs/plan.md).

- Upstream is pinned at `162c845c1dc3d0ac445951b6ef5af9f660682143`.
- `SectorLisp/GC.lean`: representation, frame, copying preservation and relocation.
- `SectorLisp/Copy.lean`: executable copier and a sharing counterexample.
- `SectorLisp/Resources.lean`: sufficient fuel and an unfolded-tree allocation bound.
- `SectorLisp/WordMove.lean`: C predecrement move, overlap and memory bounds.
- `SectorLisp/Staging.lean`: negative-pointer layout and finite C arithmetic bounds.
- `SectorLisp/StagingExample.lean`: a concrete overlapping physical-layout witness.
- `SectorLisp/CopyRegion.lean`: output-region closure derived from copy execution.
- `SectorLisp/RecursiveGC.lean`: live-memory recursive collection and an end-to-end tree theorem.
- `SectorLisp/RecursiveExample.lean`: an original-source-to-compacted-tree witness.
- `SectorLisp/Mirror.lean`: heap/tree symmetry for cdr-first abstract copying.
- `SectorLisp/RightGC.lean`: cdr-first live-memory collection and tree preservation.
- `SectorLisp/RightExample.lean`: comparison of both fixed orders on a shared DAG.
- `SectorLisp/GcTrace.lean`: mixed-order execution, memory events and recursive depth.
- `SectorLisp/MixedGC.lean`: refinement of every finite mixed-order execution.
- `SectorLisp/GcBounds.lean`: per-access RAM bounds and parameterized frame budgets.
- `SectorLisp/MixedExample.lean`: a sixteen-event mixed-order source-to-tree witness.
- `SectorLisp/GcPolicy.lean`: totality of arbitrary path/state order-selection policies.
- `SectorLisp/GcInt32.lean`: per-frame arithmetic and per-event int32 certificates.
- `SectorLisp/GcFinite.lean`: combined totality, finite resources and tree preservation.
- `SectorLisp/EvalHeap.lean`: immutable allocation, old closure and finite representation.
- `SectorLisp/HeapCompact.lean`: the complete compacted heap and its word-memory layout.
- `SectorLisp/GcBoundary.lean`: whole-heap and caller-root restoration after GC.
- `SectorLisp/GcBoundaryExample.lean`: shared-result identity and subsequent allocation.
- `tests/gc_probe.c`: probes against the unmodified upstream C reference.
- `evidence/`: logs, source-bound remote host receipts and artifact evidence.

Lean checks must run on remote host, never on the local Mac. This project has no Mathlib
or other package dependency. The toolchain is Lean `4.35.0-rc3`; runtime archive
and compiler pins are recorded in `scripts/prepare-runtime.sh`. The compiler
launcher sets the complete environment and checks its compiler binary hash.
Follow `the remote verification setup`; see [remote host notes](docs/remote-notes.md).

After syncing a genuine committed checkout and preparing its pinned runtime:

```sh
export SECTORLISP_REMOTE_SESSION=slispprover-01a247da-restore-01de877c484004ab
the remote verification setup compute submit --session "$SECTORLISP_REMOTE_SESSION" \
  --job-id UNIQUE_ID --project /path/to/verification \
  --kind lean --work-class research -- \
  /path/to/verification \
  -o .lake/build/lib/lean/SectorLisp/GC.olean SectorLisp/GC.lean
```

Compile in order: GC, Copy, Resources, WordMove, Staging, StagingExample,
CopyRegion, RecursiveGC, RecursiveExample, Mirror, RightGC, RightExample,
GcTrace, MixedGC, GcBounds, MixedExample, GcPolicy, GcInt32, GcFinite,
EvalHeap, HeapCompact, GcBoundary, GcBoundaryExample, LogicalGc, LispSemantics,
LispBasic, LogicalProperties, EvalInvariant, WordMemory, WordProcedures,
WordBasic, WordRefinement, WordExample, AtomBounds, EvalAtoms, HeapTreeBounds,
GcHeapBudget, WordAtoms, AllocationMeter, MeteredWord, WordMeterBounds,
MeterCoverage, MeterExample, GcActualBounds, MoveEvents, WordAccessBounds,
GcMoveChecks, MeterBudgets, then SectorLisp.lean.
The launcher verifies source pins and only the imported artifacts
required for the selected source, so this order also works for a fresh checkout. Use a new job ID for changed inputs. Collect status,
log and receipt using `python3 scripts/retired-run-helper UNIQUE_ID` on the Mac; this
only controls remote host and never executes Lean locally. Pull the artifact with
`remote-runner connect pull --job-id UNIQUE_ID` to verify the receipt's artifact hash.

The C observation probe can be run with `scripts/check-c.sh`. It uses the
upstream K&R C definitions, so the compiler emits deprecated-prototype warnings.
The C epilogue has a checked word-memory model; compiled C and the 8086 binary
remain unverified. See [the staging milestone](docs/c-staging.md).
The [recursive collector bridge](docs/recursive-gc.md) supplies the staging
conditions from live memory under an explicit car-before-cdr argument order.
The [two-order milestone](docs/gc-orders.md) checks cdr-first recursion as well;
the [mixed-order trace milestone](docs/gc-traces.md) adds universal finite-run
preservation and per-access RAM checks, followed by policy totality and explicit
integer-value/arithmetic certificates. Actual ABI/machine stack lowering remains open.
The [evaluator heap foundation](docs/evaluator-heap.md) restores a complete heap
after collection and preserves caller roots. The [heap-aware Lisp model](docs/lisp-evaluator-invariants.md)
has checked evaluator invariants, and the [signed-word evaluator](docs/word-evaluator.md)
refines its finite executions with exact result identities and object I/O events.
The [atom and pre-call resource layer](docs/evaluator-resources.md) records
bounded atoms and conservative heap-derived GC budgets. The [allocation meter](docs/allocation-meter.md)
records cumulative whole-run charges, including scratch, and bounds every
recorded frontier. The [actual access layer](docs/actual-access-bounds.md)
connects collector/move events and local Field/Cons checks to these bounds.
The [traced evaluator](docs/access-traces.md) retains every rule and adds checked
helper read/write traces while preserving each execution's allocation meter.
Complete evaluator event/scalar and recursion budget lowering,
symbols/character I/O and fixed 8086 refinement remain open.

The [Lean server experiment](docs/lean-server.md) demonstrates goal lookup,
in-memory proof edits and diagnostics in one remote server process. Submit
`/usr/bin/python3.9 scripts/lsp_probe.py` using `remote-runner compute --kind python`;
this is remote computation even though Python controls the protocol.

The active [machine refinement plan](docs/machine-refinement.md) starts from the
committed [512-byte image](machine/sectorlisp.bin), with source-bound remote host build
evidence and exact byte certificates. `SectorLisp/X86.lean` audits the initial
8086 state and Cons instruction decoder. Run `python3 scripts/verify-machine-evidence.py`
to check the retained evidence without executing Lean. `X86/ConsAudit` also
audits conditional six-step Cons execution from the loaded image, four-byte
fields, code/return preservation and derived resource separation; check it with
`python3 scripts/verify-machine-cons-evidence.py`. `X86/HeapRep` now connects
four-byte cells to the existing Lisp heap and proves conditional Cons allocation
and value refinement; check with `python3 scripts/verify-machine-heap-evidence.py`.
The GC body now has checked CMP/JB, memory PUSH and ADD/SUB decoding and defined
status-flag updates in the same CPU model. `X86/Gc` proves the atom/old-cell
branch executes four fetched instructions, returns the encoded original pointer
and preserves the heap and memory under explicit return-stack bounds.
`X86/GcAudit` checks the current dependency closure; run
`python3 scripts/verify-machine-gc-evidence.py` for its archived evidence.
Earlier machine audits describe their immutable source revisions. Recursive GC,
forward byte compaction, the remaining instruction subset, evaluator and
environment obligations remain open.

`X86/GcStaging` now preserves source/scratch pointer formats through actual Cons
and proves the fetched SUB/ADD/RET adjustment tail. `X86/GcStack` derives stack
store separation and heap/code frames for actual PUSH/CALL. Their retained
evidence is checked by `scripts/verify-machine-gc-staging-evidence.py` (default
staging phase; pass `machine-gc-stack` for stack proofs). Recursive composition,
forward byte compaction and complete GC/evaluator refinement remain open.
