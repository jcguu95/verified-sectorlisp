import SectorLisp.Copy
import SectorLisp.Staging

namespace SectorLisp.C

/-- References that survive compaction: old cells or allocated scratch cells. -/
def Allowed (mark base next : Nat) : Ptr → Prop
  | .atom _ => True
  | .cell a => a < mark ∨ (base ≤ a ∧ a < next)

def RegionClosed (h : Heap) (mark base next : Nat) : Prop :=
  ∀ a p q, Allowed mark base next (.cell a) → h a = some (p, q) →
    Allowed mark base next p ∧ Allowed mark base next q

theorem allowed_mono {mark base lo hi : Nat} (order : lo ≤ hi) {p : Ptr}
    (hp : Allowed mark base lo p) : Allowed mark base hi p := by
  cases p with
  | atom => trivial
  | cell a => simp only [Allowed] at *; omega

theorem regionClosed_initial {src : Heap} {mark base : Nat}
    (closed : OldClosed src mark) : RegionClosed src mark base base := by
  intro a p q ha hc
  have old : a < mark := by simp only [Allowed] at ha; omega
  have children := closed a p q old hc
  constructor
  · cases p with
    | atom => trivial
    | cell b => exact Or.inl children.1
  · cases q with
    | atom => trivial
    | cell b => exact Or.inl children.2

theorem regionClosed_write {h : Heap} {mark base next : Nat} {p q : Ptr}
    (closed : RegionClosed h mark base next) (order : mark ≤ base) (hn : base ≤ next)
    (hp : Allowed mark base (next + 1) p) (hq : Allowed mark base (next + 1) q) :
    RegionClosed (write h next (p, q)) mark base (next + 1) := by
  intro a u v ha hc
  by_cases eq : a = next
  · subst a
    have fields : (p, q) = (u, v) := by simpa [write] using hc
    cases fields
    exact ⟨hp, hq⟩
  · have before : Allowed mark base next (.cell a) := by
      simp only [Allowed] at *
      omega
    have original : h a = some (u, v) := by simpa [write, eq] using hc
    have children := closed a u v before original
    exact ⟨allowed_mono (by omega) children.1, allowed_mono (by omega) children.2⟩

/-- The output region and returned pointer are established by execution,
not included as semantic premises in the copier definition. -/
theorem copy_region_invariant {src : Heap} {mark base fuel h next p r}
    (run : copy src mark fuel h next p = some r)
    (closed : RegionClosed h mark base next) (order : mark ≤ base) (hn : base ≤ next) :
    next ≤ r.next ∧ RegionClosed r.heap mark base r.next ∧
      Allowed mark base r.next r.root := by
  induction fuel generalizing h next p r with
  | zero => simp [copy] at run
  | succ fuel ih =>
    cases p with
    | atom s =>
      simp only [copy, Option.some.injEq] at run
      cases run
      exact ⟨Nat.le_refl _, closed, trivial⟩
    | cell a =>
      by_cases ha : a < mark
      · simp only [copy, if_pos ha, Option.some.injEq] at run
        cases run
        exact ⟨Nat.le_refl _, closed, Or.inl ha⟩
      · cases hc : src a with
        | none => simp [copy, ha, hc] at run
        | some cell =>
          rcases cell with ⟨p, q⟩
          cases hp : copy src mark fuel h next p with
          | none => simp [copy, ha, hc, hp] at run
          | some rp =>
            cases hq : copy src mark fuel rp.heap rp.next q with
            | none => simp [copy, ha, hc, hp, hq] at run
            | some rq =>
              by_cases guard : rq.heap rq.next = none ∧ mark ≤ rq.next
              · simp only [copy, if_neg ha, hc, hp, hq, if_pos guard,
                  Option.some.injEq] at run
                cases run
                obtain ⟨hnp, cp, ap⟩ := ih hp closed hn
                obtain ⟨hnq, cq, aq⟩ := ih hq cp (by omega)
                refine ⟨by change next ≤ rq.next + 1; omega, ?_, ?_⟩
                · exact regionClosed_write cq order (by omega)
                    (allowed_mono (by omega) ap) (allowed_mono (by omega) aq)
                · change rq.next < mark ∨ (base ≤ rq.next ∧ rq.next < rq.next + 1)
                  exact Or.inr ⟨by omega, by omega⟩
              · simp [copy, ha, hc, hp, hq, guard] at run

theorem regionRep_of_represents {h : Heap} {mark base next p v}
    (closed : RegionClosed h mark base next) (hn : base ≤ next)
    (hv : Represents h p v) (allowed : Allowed mark base next p) :
    RegionRep h mark base (next - base) p v := by
  induction hv with
  | atom s => exact .atom s
  | @cons a p q x y hc hp hq ihp ihq =>
    have children := closed a p q allowed hc
    have vp := ihp children.1
    have vq := ihq children.2
    rcases allowed with old | ⟨lower, upper⟩
    · exact .old old hc vp vq
    · have address : a = base + (a - base) := by omega
      have hi : a - base < next - base := by omega
      rw [address] at hc ⊢
      exact .scratch hi hc vp vq

/-- Successful copying of a represented tree supplies the staging theorem's
restricted representation without assuming it as a separate input. -/
theorem copy_region_represents {src : Heap} {mark base fuel p v r}
    (closed : OldClosed src mark) (order : mark ≤ base)
    (run : copy src mark fuel src base p = some r) (hv : Represents src p v) :
    RegionRep r.heap mark base (r.next - base) r.root v := by
  obtain ⟨hn, region, root⟩ := copy_region_invariant run
    (regionClosed_initial closed) order (Nat.le_refl _)
  exact regionRep_of_represents region hn
    (copy_preserves closed run (fun _ _ => rfl) hv) root

end SectorLisp.C

#print axioms SectorLisp.C.copy_region_invariant
#print axioms SectorLisp.C.copy_region_represents
