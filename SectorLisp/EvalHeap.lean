import SectorLisp.RecursiveGC

namespace SectorLisp

/-- Immutable cons allocation only refers to earlier cells. Sharing is allowed. -/
def HeapOrdered (h : Heap) : Prop :=
  ∀ a p q, h a = some (p, q) → OldPtr a p ∧ OldPtr a q

/-- Every index before the frontier has an allocated cons. -/
def HeapPrefix (h : Heap) (next : Nat) : Prop :=
  ∀ a, a < next → ∃ p q, h a = some (p, q)

structure HeapInvariant (h : Heap) (next : Nat) : Prop where
  ordered : HeapOrdered h
  prefix : HeapPrefix h next
  fresh : FreshFrom h next

theorem oldPtr_mono {a b : Nat} (order : a ≤ b) {p : Ptr} (old : OldPtr a p) : OldPtr b p := by
  cases p with
  | atom => trivial
  | cell n => change n < a at old; change n < b; omega

theorem heapOrdered_oldClosed {h : Heap} (ordered : HeapOrdered h) (mark : Nat) :
    OldClosed h mark := by
  intro a p q ha hc
  have children := ordered a p q hc
  exact ⟨oldPtr_mono (by omega) children.1, oldPtr_mono (by omega) children.2⟩

theorem heapOrdered_write {h : Heap} {next : Nat} (ordered : HeapOrdered h)
    {p q : Ptr} (hp : OldPtr next p) (hq : OldPtr next q) :
    HeapOrdered (write h next (p, q)) := by
  intro a u v hc
  by_cases eq : a = next
  · subst a
    have fields : (p, q) = (u, v) := by simpa [write] using hc
    cases fields
    exact ⟨hp, hq⟩
  · exact ordered a u v (by simpa [write, eq] using hc)

theorem heapPrefix_write {h : Heap} {next : Nat} (prefix : HeapPrefix h next) (p q : Ptr) :
    HeapPrefix (write h next (p, q)) (next + 1) := by
  intro a ha
  by_cases eq : a = next
  · subst a
    exact ⟨p, q, write_here h next (p, q)⟩
  · obtain ⟨u, v, hc⟩ := prefix a (by omega)
    exact ⟨u, v, by simp [write, eq, hc]⟩

theorem heapInvariant_write {h : Heap} {next : Nat} (valid : HeapInvariant h next)
    {p q : Ptr} (hp : OldPtr next p) (hq : OldPtr next q) :
    HeapInvariant (write h next (p, q)) (next + 1) :=
  ⟨heapOrdered_write valid.ordered hp hq, heapPrefix_write valid.prefix p q,
    freshFrom_write valid.fresh (p, q)⟩

theorem empty_heapInvariant : HeapInvariant (fun _ => none) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a p q hc; cases hc
  · intro a ha; omega
  · intro a ha; rfl

/-- Finite representation follows from allocation history, rather than being
an extra semantic premise for every pointer produced by the evaluator. -/
theorem heapInvariant_represents {h : Heap} {next : Nat} (valid : HeapInvariant h next)
    {p : Ptr} (live : OldPtr next p) : ∃ v, Represents h p v := by
  have cells : ∀ a, a < next → ∃ v, Represents h (.cell a) v := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro ha
      obtain ⟨p, q, hc⟩ := valid.prefix a ha
      have earlier := valid.ordered a p q hc
      have repP : ∃ x, Represents h p x := by
        cases p with
        | atom s => exact ⟨.atom s, .atom s⟩
        | cell b =>
          have hb : b < a := earlier.1
          exact ih b hb (by omega)
      have repQ : ∃ y, Represents h q y := by
        cases q with
        | atom s => exact ⟨.atom s, .atom s⟩
        | cell b =>
          have hb : b < a := earlier.2
          exact ih b hb (by omega)
      obtain ⟨x, hx⟩ := repP
      obtain ⟨y, hy⟩ := repQ
      exact ⟨.cons x y, .cons hc hx hy⟩
  cases p with
  | atom s => exact ⟨.atom s, .atom s⟩
  | cell a => exact cells a live

theorem heapInvariant_alloc_represents {h : Heap} {next : Nat} (valid : HeapInvariant h next)
    {p q : Ptr} (hp : OldPtr next p) (hq : OldPtr next q) :
    ∃ x y, Represents (write h next (p, q)) (.cell next) (.cons x y) := by
  obtain ⟨x, hx⟩ := heapInvariant_represents valid hp
  obtain ⟨y, hy⟩ := heapInvariant_represents valid hq
  have extension := write_extends (valid.fresh next (Nat.le_refl _)) (p, q)
  exact ⟨x, y, .cons (write_here h next (p, q))
    (represents_mono extension hx) (represents_mono extension hy)⟩

namespace C

theorem sourceLayout_cons {h : Heap} {m : Memory} {next : Nat}
    (valid : HeapInvariant h next) (layout : SourceLayout m h) (p q : Ptr) :
    SourceLayout (consWords m next (encodePtr p) (encodePtr q)) (write h next (p, q)) := by
  intro a u v hc
  by_cases eq : a = next
  · subst a
    have fields : (p, q) = (u, v) := by simpa [write] using hc
    cases fields
    exact consWords_here m next (encodePtr p) (encodePtr q)
  · have original : h a = some (u, v) := by simpa [write, eq] using hc
    have fields := layout a u v original
    have frame := consWords_other m next (encodePtr p) (encodePtr q) a eq
    exact ⟨frame.1.trans fields.1, frame.2.trans fields.2⟩

/-- Evaluator Cons has k=0; its fresh writes preserve old identities and all
source words, and its result is represented at the new frontier. -/
theorem evaluator_cons_boundary {h : Heap} {m : Memory} {next : Nat}
    (valid : HeapInvariant h next) (layout : SourceLayout m h) {p q : Ptr}
    (hp : OldPtr next p) (hq : OldPtr next q) :
    HeapInvariant (write h next (p, q)) (next + 1) ∧
    SourceLayout (consWords m next (encodePtr p) (encodePtr q)) (write h next (p, q)) ∧
    OldAgree h (write h next (p, q)) next ∧
    (∃ x y, Represents (write h next (p, q)) (.cell next) (.cons x y)) ∧
    wordCons m (frontier next) (encodePtr p) (encodePtr q) 0 =
      ⟨consWords m next (encodePtr p) (encodePtr q), frontier (next + 1), encodePtr (.cell next)⟩ := by
  refine ⟨heapInvariant_write valid hp hq, sourceLayout_cons valid layout p q, ?_,
    heapInvariant_alloc_represents valid hp hq, ?_⟩
  · intro a ha
    have ne : a ≠ next := by omega
    simp [write, ne]
  · simpa using wordCons_frontier m 0 0 next (encodePtr p) (encodePtr q)

end C
end SectorLisp

#print axioms SectorLisp.heapInvariant_write
#print axioms SectorLisp.heapOrdered_oldClosed
#print axioms SectorLisp.heapInvariant_represents
#print axioms SectorLisp.C.evaluator_cons_boundary
