import SectorLisp.GcPolicy
import SectorLisp.GcInt32
import SectorLisp.MixedExample

namespace SectorLisp.C

/-- A single totality theorem combines the explicit finite-resource premises.
The stack parameter is an ABI bound; this is not an 8086 instruction theorem. -/
theorem policy_gc_finite (choose : OrderPolicy) {src : Heap} {mark base fuel : Nat}
    {m : Memory} {p v} (source : SourceLayout m src) (closed : OldClosed src mark)
    (order : mark ≤ base) (fresh : FreshFrom src base) (hv : Represents src p v)
    (hf : v.depth < fuel) (capacity : base + v.cells ≤ 8192) (atoms : AtomsFit32 v)
    (frameBytes availableBytes : Nat)
    (stack : frameBytes * (v.depth + 1) ≤ availableBytes) :
    ∃ out events peak next,
      wordGcPolicy choose mark (frontier mark - frontier base) fuel [] m (frontier base)
        (encodePtr p) = some out ∧
      CheckedGcRun mark (frontier mark - frontier base) m (frontier base) (encodePtr p)
        out events peak ∧
      Events32 events ∧ Int32Safe out.cx ∧ Int32Safe out.root ∧
      (∀ event, event ∈ events → -16384 ≤ event.address ∧ event.address < 16384) ∧
      frameBytes * peak ≤ availableBytes ∧
      out.cx = frontier next ∧ base ≤ next ∧ next ≤ base + v.cells ∧
      CRepresents (move (2 * (next - base)) out.memory (frontier mark) (frontier base)).memory
        out.root v := by
  obtain ⟨out, events, peak, next, exec, run, cx, lower, upper, depth, tree⟩ :=
    policy_gc_total_preserves choose source closed order fresh hv hf
  have checked := gc_int32_checked source closed order fresh hv capacity atoms run
  have safe := checked_gc_output checked
  exact ⟨out, events, peak, next, exec, checked, checked_gc_events checked, safe.1, safe.2,
    (gc_run_ram_bounds source closed order fresh hv capacity run).2.2,
    gc_run_stack_bytes source closed order fresh hv run frameBytes availableBytes stack,
    cx, lower, upper, tree⟩

def alternatingOrder : OrderPolicy := fun path _ _ _ => path.length % 2 == 1

/-- Both shared visits are distinguished by their unfolded paths. -/
theorem alternating_shared_runs :
    wordGcPolicy alternatingOrder 0 6 4 [] sharedSourceMemory (-6) (-6) =
      some ⟨sharedCollectedMemory, -14, -8⟩ := by rfl

theorem mixed_shared_checked :
    CheckedGcRun 0 6 sharedSourceMemory (-6) (-6)
      ⟨sharedCollectedMemory, -14, -8⟩ mixedEvents 4 := by
  have closed : OldClosed sharedHeap 0 := by intro a p q ha; omega
  exact gc_int32_checked shared_source_layout closed (by decide) shared_source_fresh
    shared_represents (by decide) (by simp [AtomsFit32, sharedValue]) mixed_shared_run

theorem mixed_shared_int32 : Events32 mixedEvents := checked_gc_events mixed_shared_checked

end SectorLisp.C

#print axioms SectorLisp.C.policy_gc_finite
#print axioms SectorLisp.C.alternating_shared_runs
#print axioms SectorLisp.C.mixed_shared_checked
#print axioms SectorLisp.C.mixed_shared_int32
