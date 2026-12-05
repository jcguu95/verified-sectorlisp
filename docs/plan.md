# Verification plan

Lean runs only on remote host through `the remote verification setup`. Every accepted milestone
includes source-bound receipts, downloaded artifact hashes and an axiom audit.
The local Mac holds committed sources and controls remote host; it never runs Lean.

## Completed foundations

- Tree representation, executable fuel-bounded copying, frame preservation,
  sharing counterexample and an unfolded-tree allocation bound.
- The C epilogue's signed two-word move, including overlapping regions.
- Pointer preadjustment, a conditional staging-to-tree theorem, finite RAM and
  32-bit arithmetic bounds, plus a concrete physical-layout witness.
- Persistent remote Lean server editing and independent batch verification.

## Completed milestone: recursive collector bridge (car before cdr)

1. **remote host checked:** Prove successful abstract copying returns only old or newly allocated scratch
   references, with a closed output region. Derive `RegionRep` from the actual
   copy run rather than assuming it.
2. **remote host checked:** Define a fuel-bounded signed-word collector that reads the live memory and
   performs the two `Cons` writes before returning the adjusted pointer.
   State the recursive argument order explicitly. Prove fresh scratch writes
   preserve source words and establish `StagedLayout`.
3. **remote host checked:** Combine collector correspondence, semantic preservation and the existing
   epilogue theorem. Obtain an end-to-end tree result from an initially valid
   source heap, sufficient fuel and capacity.
4. **remote host checked:** Check a shared-DAG execution and audit all theorem dependencies on remote host.

The signed-word collector now establishes the staging and region conditions
from its input heap. See [the checked scope](recursive-gc.md). The accepted
verification report binds successful source/artifact jobs; development failures
are retained separately.

## Completed milestone: the other recursive order

- **remote host checked:** Heap/tree mirror lemmas and preservation of depth/cell count.
- **remote host checked:** Cdr-first live-word recursion, source preservation, staging
  refinement and an end-to-end tree theorem with sufficient fuel.
- **remote host checked:** Check the original shared DAG under both fixed orders and audit the integrated
  modules. Record different physical layouts without assuming EQ equivalence.

## Current milestone: mixed order and resource traces

- Introduce a live-word execution relation that permits either argument order
  independently at each copied node; prove every such execution preserves the
  represented tree after compaction.
- Record load/store addresses and prove each lies in the actual finite RAM
  interval under a temporary-allocation bound.
- Record live recursive frame depth and prove a sufficient finite frame budget.
  State byte-size/ABI assumptions separately until machine stack lowering is
  verified; check integer operands and atom-code bounds explicitly.

## Subsequent milestones

- Complete C sequencing and symbol-table obligations and distinguish tree
  observations from address-sensitive `EQ` before claiming compiled-C correctness.
- Relate the evaluator's environment/application behavior to a Lisp semantics,
  then prove its GC calls satisfy the collector's input invariants and resources.
- Pin the actual 8086 binary and build a register/memory/BIOS model. Connect its
  collector and evaluator to the established semantic boundary. The C model's
  32-bit integers do not stand in for the binary's 16-bit machine state.

Each milestone is a separate reviewable commit. If a proof establishes only a
conditional bridge, its remaining hypotheses are recorded here and in the
corresponding scope document; the binary remains unverified until the final
machine refinement is checked.
