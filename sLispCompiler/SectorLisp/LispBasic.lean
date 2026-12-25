import SectorLisp.LispSemantics

namespace SectorLisp.Lisp

def Valid (st : State) : Prop := HeapInvariant st.heap st.next

/-- Each procedure preserves the heap and identities older than its entry. -/
def Keeps (st st' : State) : Prop :=
  st.next ≤ st'.next ∧ OldAgree st.heap st'.heap st.next

theorem keeps_refl (st : State) : Keeps st st := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem keeps_trans {st st1 st2 : State} (h1 : Keeps st st1) (h2 : Keeps st1 st2) : Keeps st st2 := by
  refine ⟨Nat.le_trans h1.1 h2.1, ?_⟩
  intro a ha
  exact (h2.2 a (by have := h1.1; omega)).trans (h1.2 a ha)

theorem alloc_keeps (st : State) (p q : Ptr) : Keeps st (alloc st p q) := by
  refine ⟨by change st.next ≤ st.next + 1; omega, ?_⟩
  intro a ha
  change write st.heap st.next (p, q) a = st.heap a
  have ne : a ≠ st.next := by omega
  simp [write, ne]

theorem alloc_valid {st : State} (valid : Valid st) {p q : Ptr}
    (hp : OldPtr st.next p) (hq : OldPtr st.next q) : Valid (alloc st p q) :=
  heapInvariant_write valid hp hq

theorem fetch_live {st : State} (valid : Valid st) {object p q : Ptr}
    (live : OldPtr st.next object) (fields : fetch st.heap object = some (p, q)) :
    OldPtr st.next p ∧ OldPtr st.next q := by
  cases object with
  | atom s => cases fields
  | cell a =>
    have earlier := valid.ordered a p q fields
    exact ⟨oldPtr_mono (by change a < st.next at live; omega) earlier.1,
      oldPtr_mono (by change a < st.next at live; omega) earlier.2⟩

theorem keeps_tree {st st' : State} (valid : Valid st) (keeps : Keeps st st')
    {p v} (live : OldPtr st.next p) (tree : Represents st.heap p v) :
    Represents st'.heap p v :=
  represents_old (heapOrdered_oldClosed valid.ordered st.next) keeps.2 tree live

/-- Building an input object preserves caller roots and derives a represented
result from the allocation operations. It assumes no final tree or heap layout. -/
theorem buildTree_valid {st st' : State} {v p} (run : BuildTree st v st' p) :
    Valid st → Valid st' ∧ Keeps st st' ∧ OldPtr st'.next p ∧ Represents st'.heap p v := by
  induction run with
  | atom st s =>
    intro valid
    exact ⟨valid, keeps_refl st, trivial, .atom s⟩
  | @cons st st1 st2 x y p q hp hq ihp ihq =>
    intro valid
    obtain ⟨valid1, keeps1, livep, treep⟩ := ihp valid
    obtain ⟨valid2, keeps2, liveq, treeq⟩ := ihq valid1
    have livep2 := oldPtr_mono keeps2.1 livep
    have treep2 := keeps_tree valid1 keeps2 livep treep
    have extension := write_extends (valid2.fresh st2.next (Nat.le_refl _)) (p, q)
    refine ⟨alloc_valid valid2 livep2 liveq,
      keeps_trans (keeps_trans keeps1 keeps2) (alloc_keeps st2 p q), ?_, ?_⟩
    · change st2.next < st2.next + 1
      omega
    · exact .cons (write_here st2.heap st2.next (p, q))
        (represents_mono extension treep2) (represents_mono extension treeq)

theorem buildTree_cells {st st' : State} {v p} (run : BuildTree st v st' p) :
    st'.next = st.next + v.cells := by
  induction run with
  | atom st s => simp [Value.cells]
  | @cons st st1 st2 x y p q hp hq ihp ihq =>
    change st2.next + 1 = st.next + (x.cons y).cells
    simp only [Value.cells]
    omega

theorem assoc_live {h : Heap} {next : Nat} {x env result : Ptr} (run : Assoc h x env result) :
    HeapInvariant h next → OldPtr next env → OldPtr next result := by
  induction run with
  | nil => intro valid live; trivial
  | hit fields binding =>
    intro valid live
    have pair := fetch_live (st := ⟨h, next⟩) valid live fields
    exact (fetch_live (st := ⟨h, next⟩) valid pair.1 binding).2
  | miss fields binding different tail ih =>
    intro valid live
    have pair := fetch_live (st := ⟨h, next⟩) valid live fields
    exact ih valid pair.2

/-- Both allocation orders build a valid dynamic environment and retain all
entry roots. Duplicate parameter precedence is left to the explicit Assoc list. -/
theorem pairlis_valid {st st' : State} {params args env result : Ptr}
    (run : Pairlis st params args env st' result) :
    Valid st → OldPtr st.next params → OldPtr st.next args → OldPtr st.next env →
      Valid st' ∧ Keeps st st' ∧ OldPtr st'.next result := by
  induction run with
  | nil st args env =>
    intro valid livep liveq liveEnv
    exact ⟨valid, keeps_refl st, liveEnv⟩
  | @bindingFirst st st1 st2 params args env p ps q qs tail fp fq allocated recursive ih =>
    intro valid livep liveq liveEnv
    have vp := fetch_live valid livep fp
    have vq := fetch_live valid liveq fq
    subst st1
    have valid1 := alloc_valid valid vp.1 vq.1
    have first := alloc_keeps st p q
    obtain ⟨valid2, rest, liveTail⟩ := ih valid1
      (oldPtr_mono first.1 vp.2) (oldPtr_mono first.1 vq.2) (oldPtr_mono first.1 liveEnv)
    have liveBinding : OldPtr st2.next (.cell st.next) := by
      change st.next < st2.next
      have lower := rest.1
      change st.next + 1 ≤ st2.next at lower
      omega
    exact ⟨alloc_valid valid2 liveBinding liveTail,
      keeps_trans (keeps_trans first rest) (alloc_keeps st2 (.cell st.next) tail),
      by change st2.next < st2.next + 1; omega⟩
  | @tailFirst st st1 params args env p ps q qs tail fp fq recursive ih =>
    intro valid livep liveq liveEnv
    have vp := fetch_live valid livep fp
    have vq := fetch_live valid liveq fq
    obtain ⟨valid1, rest, liveTail⟩ := ih valid vp.2 vq.2 liveEnv
    have p1 := oldPtr_mono rest.1 vp.1
    have q1 := oldPtr_mono rest.1 vq.1
    have valid2 := alloc_valid valid1 p1 q1
    have binding := alloc_keeps st1 p q
    have liveBinding : OldPtr (alloc st1 p q).next (.cell st1.next) := by
      change st1.next < st1.next + 1
      omega
    refine ⟨alloc_valid valid2 liveBinding (oldPtr_mono binding.1 liveTail),
      keeps_trans (keeps_trans rest binding) (alloc_keeps (alloc st1 p q) (.cell st1.next) tail), ?_⟩
    change st1.next + 1 < st1.next + 1 + 1
    omega

end SectorLisp.Lisp

#print axioms SectorLisp.Lisp.buildTree_valid
#print axioms SectorLisp.Lisp.buildTree_cells
#print axioms SectorLisp.Lisp.assoc_live
#print axioms SectorLisp.Lisp.pairlis_valid
