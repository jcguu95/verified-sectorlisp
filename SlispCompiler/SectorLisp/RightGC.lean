import SectorLisp.Mirror

namespace SectorLisp.C

/-- Cdr-first recursion. The second source read happens after the first call;
Cons still stores car in the car word and cdr in the cdr word. -/
def wordGcRight (mark : Nat) (k : Int) : Nat → Memory → Int → Int → Option GcResult
  | 0, _, _, _ => none
  | fuel + 1, m, cx, x =>
    if x < frontier mark then
      match wordGcRight mark k fuel m cx (m (x + 1)) with
      | none => none
      | some rq =>
        match wordGcRight mark k fuel rq.memory rq.cx (rq.memory x) with
        | none => none
        | some rp => some (wordCons rp.memory rp.cx rp.root rq.root k)
    else some ⟨m, cx, x⟩

def mirrorCopyResult (r : CopyResult) : CopyResult := ⟨mirrorHeap r.heap, r.next, r.root⟩

/-- Copying the mirrored abstract heap corresponds to direct cdr-first word
recursion on the original source, with original car/cdr layout restored. -/
theorem wordGcRight_refines {src : Heap} {mark base fuel h next p r}
    (run : copy (mirrorHeap src) mark fuel h next p = some r)
    (bound : SourceBound src base) (order : mark ≤ base) (hn : base ≤ next)
    {m : Memory} (source : SourceLayout m src)
    (layout : StagedLayout m (mirrorHeap h) mark base (next - base)) :
    ∃ out, wordGcRight mark (frontier mark - frontier base) fuel m (frontier next)
        (encodePtr p) = some (physicalResult mark base out r) ∧
      Realizes out src mark base (mirrorCopyResult r) := by
  induction fuel generalizing h next p r m with
  | zero => simp [copy] at run
  | succ fuel ih =>
    cases p with
    | atom s =>
      simp only [copy, Option.some.injEq] at run
      cases run
      refine ⟨m, ?_, source, layout⟩
      have noCopy : ¬ (s : Int) < frontier mark := by unfold frontier; omega
      simp [wordGcRight, encodePtr, noCopy, physicalResult, mapPtr]
    | cell a =>
      by_cases ha : a < mark
      · simp only [copy, if_pos ha, Option.some.injEq] at run
        cases run
        refine ⟨m, ?_, source, layout⟩
        have noCopy : ¬ cellAddress a < frontier mark := by rw [new_cell_test]; omega
        simp [wordGcRight, encodePtr, noCopy, physicalResult, mapPtr, renumber_old _ _ _ ha]
      · cases hc : mirrorHeap src a with
        | none => simp [copy, ha, hc] at run
        | some cell =>
          rcases cell with ⟨p, q⟩
          cases hp : copy (mirrorHeap src) mark fuel h next p with
          | none => simp [copy, ha, hc, hp] at run
          | some rp =>
            cases hq : copy (mirrorHeap src) mark fuel rp.heap rp.next q with
            | none => simp [copy, ha, hc, hp, hq] at run
            | some rq =>
              by_cases guard : rq.heap rq.next = none ∧ mark ≤ rq.next
              · simp only [copy, if_neg ha, hc, hp, hq, if_pos guard,
                  Option.some.injEq] at run
                cases run
                have hnp := copy_next_mono hp
                obtain ⟨mp, runp, sourcep, layoutp⟩ := ih hp hn source layout
                obtain ⟨mq, runq, sourceq, layoutq⟩ := ih hq (by omega) sourcep layoutp
                let out := consWords mq rq.next
                  (encodePtr (mapPtr (renumber mark base) rq.root))
                  (encodePtr (mapPtr (renumber mark base) rp.root))
                have hnq : base ≤ rq.next := by
                  have monotone := copy_next_mono hq
                  omega
                refine ⟨out, ?_, consWords_source bound hnq sourceq _ _, ?_⟩
                · have test : cellAddress a < frontier mark := (new_cell_test a mark).2 (by omega)
                  have original : src a = some (q, p) := by
                    simpa only [mirrorHeap_involutive] using mirrorHeap_cell hc
                  have fields := source a q p original
                  have fieldsAfter := sourcep a q p original
                  have adjusted : cellAddress rq.next + (frontier mark - frontier base) =
                      cellAddress (renumber mark base rq.next) := by
                    have idx : rq.next = base + (rq.next - base) := by omega
                    rw [idx, preadjust_pointer, renumber_scratch _ _ _ order]
                  simp only [wordGcRight, show encodePtr (.cell a) = cellAddress a from rfl,
                    if_pos test, fields.2, runp]
                  simp only [physicalResult]
                  rw [fieldsAfter.1, runq]
                  simp only [physicalResult]
                  rw [wordCons_frontier]
                  simp only [mapPtr, encodePtr, adjusted]
                  rfl
                · change StagedLayout out (mirrorHeap (write rq.heap rq.next (rp.root, rq.root)))
                    mark base (rq.next + 1 - base)
                  rw [mirrorHeap_write]
                  exact consWords_staged layoutq order hnq rq.root rp.root
              · simp [copy, ha, hc, hp, hq, guard] at run

theorem right_copy_region {src : Heap} {mark base fuel p v r}
    (closed : OldClosed src mark) (order : mark ≤ base)
    (run : copy (mirrorHeap src) mark fuel (mirrorHeap src) base p = some r)
    (hv : Represents src p v) :
    RegionRep (mirrorHeap r.heap) mark base (r.next - base) r.root v := by
  have mirrored := copy_region_represents (oldClosed_mirror closed) order run
    (represents_mirror hv)
  simpa only [Value.mirror_involutive] using regionRep_mirror mirrored

theorem right_collector_then_move {m : Memory} {src : Heap} {mark base fuel p v r}
    (source : SourceLayout m src) (bound : SourceBound src base)
    (closed : OldClosed src mark) (order : mark ≤ base) (hv : Represents src p v)
    (run : copy (mirrorHeap src) mark fuel (mirrorHeap src) base p = some r) :
    ∃ out, wordGcRight mark (frontier mark - frontier base) fuel m (frontier base)
        (encodePtr p) = some (physicalResult mark base out r) ∧
      CRepresents (move (2 * (r.next - base)) out (frontier mark) (frontier base)).memory
        (encodePtr (mapPtr (renumber mark base) r.root)) v := by
  have initial : StagedLayout m (mirrorHeap (mirrorHeap src)) mark base (base - base) := by
    simpa only [mirrorHeap_involutive] using initial_staged source closed
  obtain ⟨out, execution, original, staged⟩ := wordGcRight_refines run bound order
    (Nat.le_refl _) source initial
  exact ⟨out, execution, staging_preserves out (mirrorHeap r.heap) mark base (r.next - base)
    order staged (right_copy_region closed order run hv)⟩

theorem wordGcRight_complete_preserves {m : Memory} {src : Heap} {mark base fuel p v}
    (source : SourceLayout m src) (closed : OldClosed src mark) (order : mark ≤ base)
    (fresh : FreshFrom src base) (hv : Represents src p v) (hf : v.depth < fuel) :
    ∃ r out, copy (mirrorHeap src) mark fuel (mirrorHeap src) base p = some r ∧
      wordGcRight mark (frontier mark - frontier base) fuel m (frontier base)
        (encodePtr p) = some (physicalResult mark base out r) ∧
      base ≤ r.next ∧ r.next ≤ base + v.cells ∧
      CRepresents (move (2 * (r.next - base)) out (frontier mark) (frontier base)).memory
        (encodePtr (mapPtr (renumber mark base) r.root)) v := by
  have depth : v.mirror.depth < fuel := by simpa only [Value.mirror_depth] using hf
  obtain ⟨r, run, lower, upper, free⟩ := copy_complete (represents_mirror hv)
    (freshFrom_mirror fresh) order depth
  obtain ⟨out, execution, result⟩ := right_collector_then_move source (sourceBound_of_fresh fresh)
    closed order hv run
  exact ⟨r, out, run, execution, lower, by simpa only [Value.mirror_cells] using upper, result⟩

end SectorLisp.C

#print axioms SectorLisp.C.wordGcRight_refines
#print axioms SectorLisp.C.right_collector_then_move
#print axioms SectorLisp.C.wordGcRight_complete_preserves
