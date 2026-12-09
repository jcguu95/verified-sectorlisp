import SectorLisp.RecursiveGC

namespace SectorLisp

/-- Exchanging every car/cdr pair lets the existing car-first copier serve as
an abstract specification of cdr-first copying, without exchanging Lisp values. -/
def mirrorHeap (h : Heap) : Heap := fun a => (h a).map fun c => (c.2, c.1)

def Value.mirror : Value → Value
  | .atom s => .atom s
  | .cons x y => .cons y.mirror x.mirror

theorem mirrorHeap_involutive (h : Heap) : mirrorHeap (mirrorHeap h) = h := by
  funext a
  cases ha : h a with
  | none => simp [mirrorHeap, ha]
  | some c => rcases c with ⟨p, q⟩; simp [mirrorHeap, ha]

theorem mirrorHeap_cell {h : Heap} {a p q}
    (hc : h a = some (p, q)) : mirrorHeap h a = some (q, p) := by
  simp [mirrorHeap, hc]

theorem mirrorHeap_write (h : Heap) (a : Nat) (p q : Ptr) :
    mirrorHeap (write h a (p, q)) = write (mirrorHeap h) a (q, p) := by
  funext b
  by_cases eq : b = a <;> simp [mirrorHeap, write, eq]

theorem Value.mirror_involutive (v : Value) : v.mirror.mirror = v := by
  induction v with
  | atom s => rfl
  | cons x y ihx ihy => simp [Value.mirror, ihx, ihy]

theorem Value.mirror_depth (v : Value) : v.mirror.depth = v.depth := by
  induction v with
  | atom s => rfl
  | cons x y ihx ihy => simp [Value.mirror, Value.depth, ihx, ihy, Nat.max_comm]

theorem Value.mirror_cells (v : Value) : v.mirror.cells = v.cells := by
  induction v with
  | atom s => rfl
  | cons x y ihx ihy => simp [Value.mirror, Value.cells, ihx, ihy, Nat.add_comm]

theorem represents_mirror {h : Heap} {p v} (hv : Represents h p v) :
    Represents (mirrorHeap h) p v.mirror := by
  induction hv with
  | atom s => exact .atom s
  | cons hc hp hq ihp ihq => exact .cons (mirrorHeap_cell hc) ihq ihp

theorem oldClosed_mirror {h : Heap} {mark : Nat} (closed : OldClosed h mark) :
    OldClosed (mirrorHeap h) mark := by
  intro a p q ha hc
  have original : h a = some (q, p) := by
    have flipped := mirrorHeap_cell hc
    simpa only [mirrorHeap_involutive] using flipped
  have children := closed a q p ha original
  exact ⟨children.2, children.1⟩

theorem freshFrom_mirror {h : Heap} {base : Nat} (fresh : FreshFrom h base) :
    FreshFrom (mirrorHeap h) base := by
  intro a ha
  simp [mirrorHeap, fresh a ha]

end SectorLisp

namespace SectorLisp.C

theorem regionRep_mirror {h : Heap} {mark base count p v}
    (hv : RegionRep h mark base count p v) :
    RegionRep (mirrorHeap h) mark base count p v.mirror := by
  induction hv with
  | atom s => exact .atom s
  | old ha hc hp hq ihp ihq => exact .old ha (mirrorHeap_cell hc) ihq ihp
  | scratch hi hc hp hq ihp ihq => exact .scratch hi (mirrorHeap_cell hc) ihq ihp

end SectorLisp.C

#print axioms SectorLisp.represents_mirror
#print axioms SectorLisp.C.regionRep_mirror
