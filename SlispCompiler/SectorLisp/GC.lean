import Std

/-! A first semantic model, not yet a refinement proof for C or 8086.
Addresses grow upwards; upstream C uses negative word offsets growing downwards.
`Value` observes tree contents and atom identity, not cons-cell identity.
The collector copies from an immutable source into an extending destination.
Physical staging, byte relocation and resource bounds remain separate obligations. -/
namespace SectorLisp

inductive Ptr where
  | atom : Nat → Ptr
  | cell : Nat → Ptr
  deriving DecidableEq, Repr

inductive Value where
  | atom : Nat → Value
  | cons : Value → Value → Value
  deriving DecidableEq, Repr

abbrev Cell := Ptr × Ptr
abbrev Heap := Nat → Option Cell

inductive Represents (h : Heap) : Ptr → Value → Prop where
  | atom (s) : Represents h (.atom s) (.atom s)
  | cons {a p q x y} : h a = some (p, q) →
      Represents h p x → Represents h q y → Represents h (.cell a) (.cons x y)

/-- Extending a heap never changes a previously allocated cell. -/
def Extends (h k : Heap) : Prop := ∀ a c, h a = some c → k a = some c

theorem extends_refl (h : Heap) : Extends h h := fun _ _ hc => hc

theorem extends_trans {h k l : Heap} (hk : Extends h k) (kl : Extends k l) :
    Extends h l := fun a c hc => kl a c (hk a c hc)

theorem represents_mono {h k : Heap} (hk : Extends h k)
    {p v} (hv : Represents h p v) : Represents k p v := by
  induction hv with
  | atom s => exact .atom s
  | cons hc _ _ ihp ihq => exact .cons (hk _ _ hc) ihp ihq

/-- The representation gives a unique tree value, even when the heap shares cells. -/
theorem represents_unique {h : Heap} {p x y}
    (hx : Represents h p x) (hy : Represents h p y) : x = y := by
  induction hx generalizing y with
  | atom s => cases hy; rfl
  | cons hc hp hq ihp ihq =>
    cases hy with
    | cons hc' hp' hq' =>
      have he := Option.some.inj (hc.symm.trans hc')
      cases he
      rw [ihp hp', ihq hq']

def OldPtr (mark : Nat) : Ptr → Prop
  | .atom _ => True
  | .cell a => a < mark

/-- Immutability/allocation order ensure that old cells cannot point to new cells. -/
def OldClosed (src : Heap) (mark : Nat) : Prop :=
  ∀ a p q, a < mark → src a = some (p, q) → OldPtr mark p ∧ OldPtr mark q

def OldAgree (src dst : Heap) (mark : Nat) : Prop :=
  ∀ a, a < mark → dst a = src a

theorem represents_old {src dst : Heap} {mark : Nat}
    (closed : OldClosed src mark) (agree : OldAgree src dst mark)
    {p v} (hv : Represents src p v) (old : OldPtr mark p) :
    Represents dst p v := by
  induction hv with
  | atom s => exact .atom s
  | @cons a p q x y hc hp hq ihp ihq =>
    have children := closed a p q old hc
    exact .cons ((agree a old).trans hc) (ihp children.1) (ihq children.2)

def write (h : Heap) (a : Nat) (c : Cell) : Heap :=
  fun b => if b = a then some c else h b

theorem write_here (h : Heap) (a : Nat) (c : Cell) : write h a c a = some c := by
  simp [write]

theorem write_extends {h : Heap} {a : Nat} (fresh : h a = none) (c : Cell) :
    Extends h (write h a c) := by
  intro b d hd
  have ne : b ≠ a := by
    intro he
    subst b
    rw [fresh] at hd
    cases hd
  simp [write, ne, hd]

theorem oldAgree_mono {src h k : Heap} {mark}
    (agree : OldAgree src h mark) (hk : ∀ a, a < mark → k a = h a) :
    OldAgree src k mark := fun a ha => (hk a ha).trans (agree a ha)

/-- Execution relation for recursive copying, with a fresh final allocation.
The source is fixed; repeated visits to a shared new cell allocate separate copies.
No semantic preservation premise is hidden in this relation. -/
inductive Collect (src : Heap) (mark : Nat) : Heap → Ptr → Heap → Ptr → Prop where
  | atom (h s) : Collect src mark h (.atom s) h (.atom s)
  | old (h a) : a < mark → Collect src mark h (.cell a) h (.cell a)
  | copy {h h₁ h₂ a p q p' q' n} :
      mark ≤ a → src a = some (p, q) →
      Collect src mark h p h₁ p' → Collect src mark h₁ q h₂ q' →
      h₂ n = none → mark ≤ n →
      Collect src mark h (.cell a) (write h₂ n (p', q')) (.cell n)

/-- Every copying execution preserves already allocated destination cells
and the entire old region, including unallocated addresses in that region. -/
theorem collect_frame {src : Heap} {mark h p k q}
    (run : Collect src mark h p k q) :
    Extends h k ∧ (∀ a, a < mark → k a = h a) := by
  induction run with
  | atom => exact ⟨extends_refl _, fun _ _ => rfl⟩
  | old => exact ⟨extends_refl _, fun _ _ => rfl⟩
  | @copy h h₁ h₂ a p q p' q' n ha hc rp rq fresh hn ihp ihq =>
    refine ⟨extends_trans ihp.1 (extends_trans ihq.1 (write_extends fresh _)), ?_⟩
    intro b hb
    have ne : b ≠ n := by omega
    simp only [write, if_neg ne]
    exact (ihq.2 b hb).trans (ihp.2 b hb)

/-- Main prototype theorem: recursive copying preserves tree semantics.
It covers arbitrary finite represented DAGs and does not assume sharing preservation. -/
theorem collect_preserves {src : Heap} {mark : Nat}
    (closed : OldClosed src mark) {h p k q}
    (run : Collect src mark h p k q) (agree : OldAgree src h mark)
    {v} (hv : Represents src p v) : Represents k q v := by
  induction run generalizing v with
  | atom => cases hv; exact .atom _
  | old h a ha => exact represents_old closed agree hv ha
  | @copy h h₁ h₂ a p q p' q' n ha hc rp rq fresh hn ihp ihq =>
    cases hv with
    | cons hc' hp hq =>
      have he := Option.some.inj (hc.symm.trans hc')
      cases he
      have vp := ihp agree hp
      have agree₁ := oldAgree_mono agree (collect_frame rp).2
      have vq := ihq agree₁ hq
      have extension := write_extends fresh (p', q')
      exact .cons (write_here h₂ n (p', q'))
        (represents_mono (extends_trans (collect_frame rq).1 extension) vp)
        (represents_mono extension vq)

/-- General relocation lemma. The map can change addresses, but must preserve
atom identifiers and translate the edges of all cells covered by `image`.
Injectivity/resource safety are additional physical-runtime obligations. -/
def mapPtr (f : Nat → Nat) : Ptr → Ptr
  | .atom s => .atom s
  | .cell a => .cell (f a)

theorem relocation_preserves {h k : Heap} (f : Nat → Nat)
    (image : ∀ a p q, h a = some (p, q) →
      k (f a) = some (mapPtr f p, mapPtr f q))
    {p v} (hv : Represents h p v) : Represents k (mapPtr f p) v := by
  induction hv with
  | atom s => exact .atom s
  | cons hc _ _ ihp ihq => exact .cons (image _ _ _ hc) ihp ihq

/-- Atom equality is invariant under address relocation. -/
theorem relocation_atom_eq (f : Nat → Nat) (x y : Nat) :
    (mapPtr f (.atom x) = mapPtr f (.atom y)) ↔ x = y := by
  simp [mapPtr]

end SectorLisp

#print axioms SectorLisp.collect_preserves
#print axioms SectorLisp.collect_frame
#print axioms SectorLisp.relocation_preserves
#print axioms SectorLisp.represents_unique
