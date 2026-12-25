import SectorLisp.EvalInvariant

namespace SectorLisp.Word
open C

/-- Signed-word evaluator state. It has no abstract heap or semantic oracle. -/
structure State where
  memory : Memory
  cx : Int

def Matches (st : State) (h : Lisp.State) : Prop :=
  st.cx = frontier h.next ∧ SourceLayout st.memory h.heap

/-- The supported cons access domain and the actual two memory loads. -/
def Fields (m : Memory) (x p q : Int) : Prop :=
  x < 0 ∧ m x = p ∧ m (x + 1) = q

def alloc (st : State) (p q : Int) : State :=
  ⟨(wordCons st.memory st.cx p q 0).memory,
    (wordCons st.memory st.cx p q 0).cx⟩

theorem encode_nonnegative {p : Ptr} : 0 ≤ encodePtr p ↔ ∃ s, p = .atom s := by
  cases p with
  | atom s => exact ⟨fun _ => ⟨s, rfl⟩, fun _ => by change 0 ≤ (s : Int); omega⟩
  | cell a =>
    have negative := cellAddress_negative a
    simp only [encodePtr]
    constructor
    · intro h; omega
    · rintro ⟨s, h⟩; cases h

theorem encode_zero {p : Ptr} : encodePtr p = 0 ↔ p = .atom 0 := by
  exact ⟨fun eq => encodePtr_injective eq, fun eq => by rw [eq]; rfl⟩

theorem fields_encode {m : Memory} {h : Heap} (layout : SourceLayout m h)
    {x p q : Ptr} (fields : Lisp.fetch h x = some (p, q)) :
    Fields m (encodePtr x) (encodePtr p) (encodePtr q) := by
  cases x with
  | atom s => cases fields
  | cell a => exact ⟨cellAddress_negative a, layout a p q fields⟩

/-- A successful concrete load from a live pointer identifies the abstract
fields. This conclusion is derived from the input layout and heap validity. -/
theorem fields_decode {st : State} {h : Lisp.State} (matchState : Matches st h)
    (valid : Lisp.Valid h) {x : Ptr} (live : OldPtr h.next x) {p q : Int}
    (fields : Fields st.memory (encodePtr x) p q) :
    ∃ u v, Lisp.fetch h.heap x = some (u, v) ∧
      p = encodePtr u ∧ q = encodePtr v ∧ OldPtr h.next u ∧ OldPtr h.next v := by
  cases x with
  | atom s => have positive : 0 ≤ encodePtr (.atom s) := by change 0 ≤ (s : Int); omega
              have negative := fields.1
              omega
  | cell a =>
    obtain ⟨u, v, found⟩ := valid.filled a live
    have encoded := matchState.2 a u v found
    have children := Lisp.fetch_live valid live found
    exact ⟨u, v, found, fields.2.1.symm.trans encoded.1,
      fields.2.2.symm.trans encoded.2, children⟩

theorem alloc_matches {st : State} {h : Lisp.State} (matchState : Matches st h)
    (p q : Ptr) : Matches (alloc st (encodePtr p) (encodePtr q)) (Lisp.alloc h p q) ∧
      st.cx - 2 = encodePtr (.cell h.next) := by
  have cons := wordCons_frontier st.memory 0 0 h.next (encodePtr p) (encodePtr q)
  simp only [Int.sub_self, Int.add_zero] at cons
  constructor
  · unfold Matches alloc
    rw [matchState.1, cons]
    exact ⟨rfl, sourceLayout_cons matchState.2 p q⟩
  · rw [matchState.1]
    change frontier h.next - 2 = cellAddress h.next
    unfold frontier cellAddress
    omega

theorem tree_encode {m : Memory} {h : Heap} (layout : SourceLayout m h)
    {p v} (tree : Represents h p v) : CRepresents m (encodePtr p) v := by
  induction tree with
  | atom s => exact .atom s
  | @cons a p q x y fields hp hq ihp ihq =>
    have words := layout a p q fields
    apply CRepresents.cons (cellAddress_negative a)
    · rw [words.1]; exact ihp
    · rw [words.2]; exact ihq

theorem tree_decode {st : State} {h : Lisp.State} (matchState : Matches st h)
    (valid : Lisp.Valid h) {p v} (live : OldPtr h.next p)
    (tree : CRepresents st.memory (encodePtr p) v) : Represents h.heap p v := by
  generalize encoded : encodePtr p = word at tree
  induction tree generalizing p with
  | atom s =>
    have eq : p = .atom s := encodePtr_injective encoded
    subst p
    exact .atom s
  | @cons a x y negative hp hq ihp ihq =>
    cases p with
    | atom s => have positive : 0 ≤ (s : Int) := by omega
                change (s : Int) = a at encoded
                omega
    | cell b =>
      obtain ⟨u, v, found, eqp, eqq, livep, liveq⟩ := fields_decode matchState valid live
        (by rw [encoded]; exact ⟨negative, rfl, rfl⟩)
      exact .cons found (ihp livep eqp.symm) (ihq liveq eqq.symm)

/-- Gc plus its actual descending two-word move. The count is justified by
the final allocation counter, not by a representation postcondition. -/
inductive Collect (mark : Nat) : State → Int → State → Int → Prop where
  | run {st x out events peak} {count : Nat} :
      GcRun mark (frontier mark - st.cx) st.memory st.cx x out events peak →
      out.cx = st.cx - 2 * (count : Int) →
      Collect mark st x
        ⟨(move (2 * count) out.memory (frontier mark) st.cx).memory,
          frontier mark - 2 * (count : Int)⟩ out.root

theorem collect_refines {mark : Nat} {st st' : State} {x result : Int}
    (run : Collect mark st x st' result) {h : Lisp.State} {p : Ptr}
    (matchState : Matches st h) (valid : Lisp.Valid h) (order : mark ≤ h.next)
    (input : x = encodePtr p) (live : OldPtr h.next p) :
    ∃ h' root', C.HeapCollect mark h.heap h.next p h'.heap h'.next root' ∧
      Matches st' h' ∧ result = encodePtr root' ∧ Lisp.Valid h' ∧
      OldPtr h'.next root' ∧ OldAgree h.heap h'.heap mark := by
  cases run with
  | @run out events peak count gc counter =>
    obtain ⟨v, tree⟩ := heapInvariant_represents valid live
    rw [matchState.1, input] at gc
    obtain ⟨h', next', root', count', collected, rootEq, cxEq, nextEq,
      layout, valid', live', tree', agree, size⟩ :=
      word_gc_heapCollect valid matchState.2 order tree gc
    have countEq : count = count' := by
      rw [matchState.1] at counter
      rw [cxEq] at counter
      unfold frontier at counter
      simp only [Int.natCast_add] at counter
      omega
    subst count'
    refine ⟨⟨h', next'⟩, root', collected, ⟨?_, ?_⟩, rootEq, valid', live', agree⟩
    · change frontier mark - 2 * (count : Int) = frontier next'
      rw [nextEq]
      unfold frontier
      simp only [Int.natCast_add]
      omega
    · change SourceLayout (move (2 * count) out.memory (frontier mark) st.cx).memory h'
      rw [matchState.1]
      exact layout

end SectorLisp.Word

#print axioms SectorLisp.Word.fields_decode
#print axioms SectorLisp.Word.alloc_matches
#print axioms SectorLisp.Word.tree_encode
#print axioms SectorLisp.Word.tree_decode
#print axioms SectorLisp.Word.collect_refines
