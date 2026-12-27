import SectorLispWasm.RepairedRawGcAddressPermutation

namespace SectorLisp.WasmBridge.RawGcBoundary

/-- Exact contiguous, disjoint allocation intervals of every recursive child.
    Equal-valued nodes occupy separate occurrence addresses; old cells stay opaque.
    The plan records both original traversal orders without changing source heaps. -/
inductive LaidOut (mark : Nat) (heap : Heap) : {shape : Shape} → Nat → Ptr → Plan shape → Prop where
  | atom (base s) : LaidOut mark heap base (.atom s) (.atom s)
  | old (base a) : a<mark → LaidOut mark heap base (.cell a) (.old a)
  | carFirst {v w base p q} {head : Plan v} {tail : Plan w} :
      LaidOut mark heap base p head → LaidOut mark heap (base+v.cells) q tail →
      heap (base+v.cells+w.cells)=some (p,q) →
      LaidOut mark heap base (.cell (base+v.cells+w.cells)) (.carFirst head tail)
  | cdrFirst {v w base p q} {head : Plan v} {tail : Plan w} :
      LaidOut mark heap (base+w.cells) p head → LaidOut mark heap base q tail →
      heap (base+v.cells+w.cells)=some (p,q) →
      LaidOut mark heap base (.cell (base+v.cells+w.cells)) (.cdrFirst head tail)

/-- Preserve the exact layout through old-prefix heap agreement, without
    adding cells or altering the recursive allocation intervals. -/
theorem laid_out_heap_transport {shape : Shape} {plan : Plan shape} {mark base : Nat}
    {heap out : Heap} {pointer : Ptr} (source : LaidOut mark heap base pointer plan) :
    (∀ address, address<base+shape.cells → out address=heap address) →
      LaidOut mark out base pointer plan := by
  induction source with
  | atom base s => intro agree;exact .atom base s
  | old base a bound => intro agree;exact .old base a bound
  | @carFirst v w base p q head tail first second found ihHead ihTail =>
    intro agree
    have parent : base+v.cells+w.cells<base+(Shape.node v w).cells := by simp only [Shape.cells];omega
    exact .carFirst (ihHead (fun a bound=>agree a (by simp only [Shape.cells];omega)))
      (ihTail (fun a bound=>agree a (by simp only [Shape.cells];omega))) (by rw [agree _ parent];exact found)
  | @cdrFirst v w base p q head tail first second found ihHead ihTail =>
    intro agree
    have parent : base+v.cells+w.cells<base+(Shape.node v w).cells := by simp only [Shape.cells];omega
    exact .cdrFirst (ihHead (fun a bound=>agree a (by simp only [Shape.cells];omega)))
      (ihTail (fun a bound=>agree a (by simp only [Shape.cells];omega))) (by rw [agree _ parent];exact found)

/-- Any finite mixed-order logical GC constructs its precise allocation plan
    and disjoint child intervals in the actual result heap. Neither a plan,
    layout, destination state nor represented tree is an input. -/
theorem logical_gc_allocation_layout {src heap : Heap} {mark next : Nat} {pointer : Ptr} {result : CopyResult}
    (source : LogicalGc src mark heap next pointer result) :
    ∃ shape, ∃ plan : Plan shape, Visit src mark pointer shape ∧
      result.next=next+shape.cells ∧ LaidOut mark result.heap next result.root plan := by
  induction source with
  | atom heap next s => exact ⟨.atom s,.atom s,.atom s,rfl,.atom next s⟩
  | old heap next a bound => exact ⟨.old a,.old a,.old a bound,rfl,.old next a bound⟩
  | @carFirst heap next a p q rp rq order found head tail ihHead ihTail =>
    obtain ⟨v,headPlan,headVisit,headCount,headLayout⟩:=ihHead
    obtain ⟨w,tailPlan,tailVisit,tailCount,tailLayout⟩:=ihTail
    have rootBase : rq.next=next+v.cells+w.cells := by omega
    have headFinal := laid_out_heap_transport headLayout
      (out:=write rq.heap rq.next (rp.root,rq.root)) (fun address bound=>by
        have earlier : address<rp.next := by omega
        have different : address≠rq.next := by omega
        rw [write,ite_eq_right different]
        exact logical_gc_heap_frame tail address (Or.inl earlier))
    have tailFinal := laid_out_heap_transport tailLayout
      (out:=write rq.heap rq.next (rp.root,rq.root)) (fun address bound=>by
        have different : address≠rq.next := by omega
        simp only [write,ite_eq_right different])
    have second : LaidOut mark (write rq.heap rq.next (rp.root,rq.root))
        (next+v.cells) rq.root tailPlan := by simpa only [headCount] using tailFinal
    have parent := LaidOut.carFirst headFinal second
      (show (write rq.heap rq.next (rp.root,rq.root)) (next+v.cells+w.cells)=some (rp.root,rq.root) by
        rw [←rootBase];simp [write])
    rw [←rootBase] at parent
    exact ⟨.node v w,.carFirst headPlan tailPlan,.node order found headVisit tailVisit,
      by simp only [Shape.cells];omega,parent⟩
  | @cdrFirst heap next a p q rp rq order found tail head ihTail ihHead =>
    obtain ⟨w,tailPlan,tailVisit,tailCount,tailLayout⟩:=ihTail
    obtain ⟨v,headPlan,headVisit,headCount,headLayout⟩:=ihHead
    have rootBase : rp.next=next+v.cells+w.cells := by omega
    have tailFinal := laid_out_heap_transport tailLayout
      (out:=write rp.heap rp.next (rp.root,rq.root)) (fun address bound=>by
        have earlier : address<rq.next := by omega
        have different : address≠rp.next := by omega
        rw [write,ite_eq_right different]
        exact logical_gc_heap_frame head address (Or.inl earlier))
    have headFinal := laid_out_heap_transport headLayout
      (out:=write rp.heap rp.next (rp.root,rq.root)) (fun address bound=>by
        have different : address≠rp.next := by omega
        simp only [write,ite_eq_right different])
    have first : LaidOut mark (write rp.heap rp.next (rp.root,rq.root))
        (next+w.cells) rp.root headPlan := by simpa only [tailCount] using headFinal
    have parent := LaidOut.cdrFirst first tailFinal
      (show (write rp.heap rp.next (rp.root,rq.root)) (next+v.cells+w.cells)=some (rp.root,rq.root) by
        rw [←rootBase];simp [write])
    rw [←rootBase] at parent
    exact ⟨.node v w,.cdrFirst headPlan tailPlan,.node order found headVisit tailVisit,
      by simp only [Shape.cells];omega,parent⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.laid_out_heap_transport
#print axioms SectorLisp.WasmBridge.RawGcBoundary.logical_gc_allocation_layout
