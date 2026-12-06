import SectorLisp.MoveEvents
import SectorLisp.WordMeterBounds

namespace SectorLisp.C

theorem allowed_ptr_int32 {mark base next : Nat} (order : mark ≤ base) (lower : base ≤ next)
    (capacity : next ≤ 8192) {p : Ptr} (allowed : Allowed mark base next p)
    (atoms : PtrAtoms 2147483647 p) : Int32Safe (encodePtr (mapPtr (renumber mark base) p)) := by
  cases p with
  | atom s => change s ≤ 2147483647 at atoms; change Int32Safe (s : Int); unfold Int32Safe; constructor <;> omega
  | cell a => exact cellAddress_int32 (by have := renumber_lt_next order lower allowed; omega)

/-- Every scratch word contains a bounded final-layout pointer. The heap,
staging and atom facts are later derived from the actual collector run. -/
theorem staged_values32 {h : Heap} {m : Memory} {mark base count : Nat}
    (order : mark ≤ base) (valid : HeapInvariant h (base + count))
    (staged : StagedLayout m h mark base count) (closed : RegionClosed h mark base (base + count))
    (atoms : HeapAtoms 2147483647 h) (capacity : base + count ≤ 8192) :
    SourceValues32 m (frontier base) (2 * count) := by
  intro j hj
  let i := j / 2
  have hi : i < count := by dsimp [i]; omega
  obtain ⟨p, q, found⟩ := valid.filled (base + i) (by omega)
  have allowedCell : Allowed mark base (base + count) (.cell (base + i)) :=
    Or.inr ⟨by omega, by omega⟩
  have children := closed (base + i) p q allowedCell found
  have bounded := atoms (base + i) p q found
  have encoded := staged.2 i p q hi found
  have safeP := allowed_ptr_int32 order (by omega : base ≤ base + count) capacity children.1 bounded.1
  have safeQ := allowed_ptr_int32 order (by omega : base ≤ base + count) capacity children.2 bounded.2
  have split : j = 2 * i ∨ j = 2 * i + 1 := by dsimp [i]; omega
  rcases split with even | odd
  · have address : frontier base - (j + 1 : Nat) = cellAddress (base + i) + 1 := by
      unfold frontier cellAddress
      simp only [Int.natCast_add]
      omega
    rw [address, encoded.2]
    exact safeQ
  · have address : frontier base - (j + 1 : Nat) = cellAddress (base + i) := by
      unfold frontier cellAddress
      simp only [Int.natCast_add]
      omega
    rw [address, encoded.1]
    exact safeP

/-- Derive the move's source-value contract from actual GC, including copied
shared DAGs and mixed recursive orders. It is not an assumed GC postcondition. -/
theorem gc_scratch_values32 {src : Heap} {mark base count : Nat} {m : Memory} {p out events peak}
    (valid : HeapInvariant src base) (source : SourceLayout m src) (order : mark ≤ base)
    (atoms : HeapAtoms 2147483647 src) (live : OldPtr base p) (root : PtrAtoms 2147483647 p)
    (run : GcRun mark (frontier mark - frontier base) m (frontier base) (encodePtr p) out events peak)
    (counter : out.cx = frontier (base + count)) (capacity : base + count ≤ 8192) :
    SourceValues32 out.memory (frontier base) (2 * count) := by
  obtain ⟨v, tree⟩ := heapInvariant_represents valid live
  have closed := heapOrdered_oldClosed valid.ordered mark
  obtain ⟨r, summary, validR, logical⟩ := mixed_gc_logical (sourceBound_of_fresh valid.fresh)
    closed order tree (Nat.le_refl _) (initial_heapState source closed valid.fresh) valid run
  have nextEq : r.next = base + count := by
    have cx := summary_cx summary
    rw [counter] at cx
    unfold frontier at cx
    omega
  have countEq : r.next - base = count := by omega
  have vr : HeapInvariant r.heap (base + count) := by rw [← nextEq]; exact validR
  have staged := summary.state.staged
  rw [countEq] at staged
  have region := summary.state.closed
  rw [nextEq] at region
  have bounded := (logical_gc_atoms logical atoms atoms root).1
  exact staged_values32 order vr staged region bounded capacity

end SectorLisp.C

namespace SectorLisp.Word.Metered
open C

/-- The collector and actual move have safe addresses and values under the
call's cumulative allocation charge. All staging/atom contracts are derived
from the input heap and the actual operations. -/
theorem collect_events_checked {mark : Nat} {st st' : State} {x result : Int} {meter : Meter}
    (run : Collect mark st x st' result meter) {h : Lisp.State} {p : Ptr}
    (matched : Matches st h) (valid : Lisp.Valid h) (order : mark ≤ h.next)
    (input : x = encodePtr p) (live : OldPtr h.next p)
    (atoms : HeapAtoms 2147483647 h.heap) (root : PtrAtoms 2147483647 p)
    (capacity : h.next + meter.allocations ≤ 8192) :
    ∃ (scratch : GcResult) (gcEvents moveEvents : List Access) (count peak : Nat) (moved : MoveResult),
      GcRun mark (frontier mark - st.cx) st.memory st.cx x scratch gcEvents peak ∧
      CheckedGcRun mark (frontier mark - st.cx) st.memory st.cx x scratch gcEvents peak ∧
      scratch.cx = st.cx - 2 * (count : Int) ∧ meter.allocations = count ∧
      MoveRun (2 * count) scratch.memory (frontier mark) st.cx moved moveEvents ∧
      st'.memory = moved.memory ∧ st'.cx = moved.a ∧ moved.b = scratch.cx ∧
      Events32 (gcEvents ++ moveEvents) ∧
      (∀ event, event ∈ gcEvents ++ moveEvents → -16384 ≤ event.address ∧ event.address < 16384) := by
  cases run with
  | @run out events peak count gc counter =>
    change h.next + count ≤ 8192 at capacity
    obtain ⟨v, tree⟩ := heapInvariant_represents valid live
    have fit := (valueAtoms_int32 v).mp (heapAtoms_tree atoms root tree)
    have closed := heapOrdered_oldClosed valid.ordered mark
    have scratchCx : out.cx = frontier (h.next + count) := by
      rw [counter, matched.1]
      unfold frontier
      simp only [Int.natCast_add]
      omega
    have lower : -16384 ≤ out.cx := by rw [scratchCx]; unfold frontier; omega
    have raw := gc
    rw [matched.1, input] at raw
    have checked := gc_int32_actual matched.2 closed order valid.fresh tree fit raw lower
    have ram := (gc_ram_actual matched.2 closed order valid.fresh tree raw lower).2
    have values := gc_scratch_values32 valid matched.2 order atoms live root raw scratchCx capacity
    rw [← matched.1] at values
    obtain ⟨moveEvents, moved⟩ := moveRun_exists (2 * count) out.memory (frontier mark) st.cx
    have moveOrder : st.cx ≤ frontier mark := by rw [matched.1]; unfold frontier; omega
    have castTwo : ((2 : Nat) : Int) = 2 := by decide
    have moveLower : -16384 ≤ st.cx - (2 * count : Nat) := by
      rw [counter] at lower
      simpa only [Int.natCast_mul, castTwo] using lower
    have moveUpper : frontier mark ≤ 16384 := by unfold frontier; omega
    have moveInts := moveRun_events32 moved moveOrder moveLower moveUpper values
    have moveRam := moveRun_ram moved moveOrder moveLower moveUpper
    have finals := move_frontiers (2 * count) out.memory (frontier mark) st.cx
    rw [← matched.1, ← input] at checked
    refine ⟨out, events, moveEvents, count, peak, move (2 * count) out.memory (frontier mark) st.cx,
      gc, checked, counter, rfl, moved, rfl, ?_, ?_, events32_append (checked_gc_events checked) moveInts, ?_⟩
    · change frontier mark - 2 * (count : Int) = (move (2 * count) out.memory (frontier mark) st.cx).a
      rw [finals.1]
      simp only [Int.natCast_mul, castTwo]
    · rw [finals.2, counter]
      simp only [Int.natCast_mul, castTwo]
    · intro event member
      rcases List.mem_append.mp member with fromGc | fromMove
      · exact ram event fromGc
      · exact moveRam event fromMove

end SectorLisp.Word.Metered

#print axioms SectorLisp.C.allowed_ptr_int32
#print axioms SectorLisp.C.staged_values32
#print axioms SectorLisp.C.gc_scratch_values32
#print axioms SectorLisp.Word.Metered.collect_events_checked
