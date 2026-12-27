import SectorLispWasm.RepairedRawMixedGcBoundary

namespace SectorLisp.WasmBridge.RawGcBoundary

private theorem frontier {src heap : Heap} {mark next : Nat} {pointer : Ptr} {result : CopyResult}
    (source : LogicalGc src mark heap next pointer result) : next≤result.next := by
  obtain ⟨shape,visited,count,root⟩:=logical_gc_visit source
  omega

/-- Every mixed-order logical GC writes only its exact allocation interval.
    Unvisited old cells, including dangling/cyclic fields, are retained. -/
theorem logical_gc_heap_frame {src heap : Heap} {mark next : Nat} {pointer : Ptr} {result : CopyResult}
    (source : LogicalGc src mark heap next pointer result) (address : Nat)
    (outside : address<next ∨ result.next≤address) : result.heap address=heap address := by
  induction source with
  | atom => rfl
  | old => rfl
  | @carFirst heap next a p q rp rq order found head tail ihHead ihTail =>
    have headGrow:=frontier head
    have tailGrow:=frontier tail
    have different : address≠rq.next := by dsimp at outside;omega
    change (write rq.heap rq.next (rp.root,rq.root)) address=heap address
    rw [show (write rq.heap rq.next (rp.root,rq.root)) address=rq.heap address by simp only [write,ite_eq_right different]]
    exact (ihTail (by dsimp at outside;omega)).trans (ihHead (by dsimp at outside;omega))
  | @cdrFirst heap next a p q rp rq order found tail head ihTail ihHead =>
    have tailGrow:=frontier tail
    have headGrow:=frontier head
    have different : address≠rp.next := by dsimp at outside;omega
    change (write rp.heap rp.next (rp.root,rq.root)) address=heap address
    rw [show (write rp.heap rp.next (rp.root,rq.root)) address=rp.heap address by simp only [write,ite_eq_right different]]
    exact (ihHead (by dsimp at outside;omega)).trans (ihTail (by dsimp at outside;omega))

/-- A fresh destination stays fresh beyond the exact mixed-order GC frontier. -/
theorem logical_gc_fresh {src heap : Heap} {mark next : Nat} {pointer : Ptr} {result : CopyResult}
    (source : LogicalGc src mark heap next pointer result) (fresh : FreshFrom heap next) :
    FreshFrom result.heap result.next := by
  intro address bound
  rw [logical_gc_heap_frame source address (Or.inr bound)]
  exact fresh address (Nat.le_trans (frontier source) bound)

/-- Finite visited shape placed in an actual heap allocation interval. Old
    pointers are opaque identities below mark; new nodes are actual stored cells.
    This is a boundary tree, not a claim of whole-heap liveness or pointer equality. -/
inductive Placed (mark base next : Nat) (heap : Heap) : Ptr → Shape → Prop where
  | atom (s) : Placed mark base next heap (.atom s) (.atom s)
  | old (a) : a<mark → Placed mark base next heap (.cell a) (.old a)
  | node {address p q v w} : base≤address → address<next → heap address=some (p,q) →
      Placed mark base next heap p v → Placed mark base next heap q w →
      Placed mark base next heap (.cell address) (.node v w)

/-- Retain a placed boundary tree through exact old-prefix agreement and
    monotone frontier growth. No global field-liveness premise is added. -/
theorem placed_heap_mono {mark base next later : Nat} {heap out : Heap} {pointer : Ptr} {shape : Shape}
    (source : Placed mark base next heap pointer shape) (growth : next≤later)
    (agree : ∀ address, address<next → out address=heap address) :
    Placed mark base later out pointer shape := by
  induction source with
  | atom s => exact .atom s
  | old a bound => exact .old a bound
  | node lower upper found head tail ihHead ihTail =>
    exact .node lower (Nat.lt_of_lt_of_le upper growth) (by rw [agree _ upper];exact found) ihHead ihTail

/-- Every finite mixed GC places the same uniquely source-determined boundary
    shape in its result heap. Disjoint recursive allocation intervals preserve
    earlier child nodes; opaque old cells are never dereferenced. -/
theorem logical_gc_placed {src heap : Heap} {mark next base : Nat} {pointer : Ptr} {result : CopyResult}
    (source : LogicalGc src mark heap next pointer result) (lower : base≤next) :
    ∃ shape, Visit src mark pointer shape ∧ Placed mark base result.next result.heap result.root shape := by
  induction source with
  | atom heap next s => exact ⟨.atom s,.atom s,.atom s⟩
  | old heap next a bound => exact ⟨.old a,.old a bound,.old a bound⟩
  | @carFirst heap next a p q rp rq order found head tail ihHead ihTail =>
    have headGrow:=frontier head
    have tailGrow:=frontier tail
    obtain ⟨v,headVisit,headPlaced⟩:=ihHead lower
    obtain ⟨w,tailVisit,tailPlaced⟩:=ihTail (by omega)
    have keptHead:=placed_heap_mono headPlaced tailGrow
      (fun address bound=>logical_gc_heap_frame tail address (Or.inl bound))
    have keep : ∀ address, address<rq.next →
        (write rq.heap rq.next (rp.root,rq.root)) address=rq.heap address := by
      intro address bound
      simp only [write,ite_eq_right (show address≠rq.next by omega)]
    have headFinal:=placed_heap_mono keptHead (Nat.le_succ _) keep
    have tailFinal:=placed_heap_mono tailPlaced (Nat.le_succ _) keep
    exact ⟨.node v w,.node order found headVisit tailVisit,
      .node (by omega) (Nat.lt_succ_self _) (by simp [write]) headFinal tailFinal⟩
  | @cdrFirst heap next a p q rp rq order found tail head ihTail ihHead =>
    have tailGrow:=frontier tail
    have headGrow:=frontier head
    obtain ⟨w,tailVisit,tailPlaced⟩:=ihTail lower
    obtain ⟨v,headVisit,headPlaced⟩:=ihHead (by omega)
    have keptTail:=placed_heap_mono tailPlaced headGrow
      (fun address bound=>logical_gc_heap_frame head address (Or.inl bound))
    have keep : ∀ address, address<rp.next →
        (write rp.heap rp.next (rp.root,rq.root)) address=rp.heap address := by
      intro address bound
      simp only [write,ite_eq_right (show address≠rp.next by omega)]
    have headFinal:=placed_heap_mono headPlaced (Nat.le_succ _) keep
    have tailFinal:=placed_heap_mono keptTail (Nat.le_succ _) keep
    exact ⟨.node v w,.node order found headVisit tailVisit,
      .node (by omega) (Nat.lt_succ_self _) (by simp [write]) headFinal tailFinal⟩

/-- Any two permitted finite GC orders have result heaps containing the same
    boundary shape, with exact opaque old-pointer identities and stored new
    nodes. This does not yet establish an identity-preserving heap bijection. -/
theorem logical_gc_same_placed_shape {src heap : Heap} {mark next base : Nat} {pointer : Ptr}
    {left right : CopyResult} (first : LogicalGc src mark heap next pointer left)
    (second : LogicalGc src mark heap next pointer right) (lower : base≤next) :
    ∃ shape, Placed mark base left.next left.heap left.root shape ∧
      Placed mark base right.next right.heap right.root shape := by
  obtain ⟨v,leftVisit,leftPlaced⟩:=logical_gc_placed first lower
  obtain ⟨w,rightVisit,rightPlaced⟩:=logical_gc_placed second lower
  have same:=visit_unique leftVisit rightVisit
  subst w
  exact ⟨v,leftPlaced,rightPlaced⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.logical_gc_heap_frame
#print axioms SectorLisp.WasmBridge.RawGcBoundary.logical_gc_fresh
#print axioms SectorLisp.WasmBridge.RawGcBoundary.placed_heap_mono
#print axioms SectorLisp.WasmBridge.RawGcBoundary.logical_gc_placed
#print axioms SectorLisp.WasmBridge.RawGcBoundary.logical_gc_same_placed_shape
