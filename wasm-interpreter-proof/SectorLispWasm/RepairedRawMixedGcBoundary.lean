import SectorLispWasm.RepairedRawCopySourceBounds

namespace SectorLisp.WasmBridge.RawGcBoundary

/-- The finite part actually visited by GC. Old cells are opaque identities;
    their contents need not exist or have a globally represented tree. -/
inductive Shape where
  | atom (symbol : Nat)
  | old (address : Nat)
  | node (head tail : Shape)
  deriving DecidableEq

def Shape.cells : Shape → Nat
  | .atom _ | .old _ => 0
  | .node p q => p.cells+q.cells+1

def Shape.depth : Shape → Nat
  | .atom _ | .old _ => 0
  | .node p q => 1+max p.depth q.depth

def Shape.rootAt : Shape → Nat → Ptr
  | .atom s,_ => .atom s
  | .old a,_ => .cell a
  | .node _ _,next => .cell (next-1)

/-- Source reads stop exactly at mark. No global child liveness, ordering or
    atom-field restriction is included. -/
inductive Visit (src : Heap) (mark : Nat) : Ptr → Shape → Prop where
  | atom (s) : Visit src mark (.atom s) (.atom s)
  | old (a) : a<mark → Visit src mark (.cell a) (.old a)
  | node {a p q v w} : mark≤a → src a=some (p,q) →
      Visit src mark p v → Visit src mark q w → Visit src mark (.cell a) (.node v w)

/-- Immutable source reads determine a unique finite visited shape, even when
    recursive collection orders differ. Old opaque identities are retained. -/
theorem visit_unique {src : Heap} {mark : Nat} {pointer : Ptr} {v w : Shape}
    (left : Visit src mark pointer v) (right : Visit src mark pointer w) : v=w := by
  induction left generalizing w with
  | atom s => cases right;rfl
  | old a bound =>
    cases right with
    | old => rfl
    | node order => omega
  | @node a p q v w order found head tail ihHead ihTail =>
    cases right with
    | old bound => omega
    | @node _ u z x y order' found' head' tail' =>
      have same : (p,q)=(u,z):=Option.some.inj (found.symm.trans found')
      cases same
      rw [ihHead head',ihTail tail']

/-- Both permitted GC orders derive the same kind of finite visited shape,
    exact allocation count and last-allocated root identity. No destination
    freshness, heap liveness or represented-tree premise is needed. -/
theorem logical_gc_visit {src heap : Heap} {mark next : Nat} {pointer : Ptr} {result : CopyResult}
    (source : LogicalGc src mark heap next pointer result) :
    ∃ shape, Visit src mark pointer shape ∧ result.next=next+shape.cells ∧
      result.root=shape.rootAt result.next := by
  induction source with
  | atom heap next s => exact ⟨.atom s,.atom s,rfl,rfl⟩
  | old heap next a bound => exact ⟨.old a,.old a bound,rfl,rfl⟩
  | @carFirst heap next a p q rp rq order found head tail ihHead ihTail =>
    obtain ⟨v,visitedHead,countHead,rootHead⟩:=ihHead
    obtain ⟨w,visitedTail,countTail,rootTail⟩:=ihTail
    refine ⟨.node v w,.node order found visitedHead visitedTail,?_,?_⟩
    · simp only [Shape.cells];omega
    · simp only [Shape.rootAt,Nat.add_sub_cancel]
  | @cdrFirst heap next a p q rp rq order found tail head ihTail ihHead =>
    obtain ⟨w,visitedTail,countTail,rootTail⟩:=ihTail
    obtain ⟨v,visitedHead,countHead,rootHead⟩:=ihHead
    refine ⟨.node v w,.node order found visitedHead visitedTail,?_,?_⟩
    · simp only [Shape.cells];omega
    · simp only [Shape.rootAt,Nat.add_sub_cancel]

/-- Arbitrary mixed-order finite GC results agree on allocation count and
    root identity, even though their heaps may differ. -/
theorem logical_gc_frontier_root_unique {src heap : Heap} {mark next : Nat} {pointer : Ptr}
    {left right : CopyResult} (first : LogicalGc src mark heap next pointer left)
    (second : LogicalGc src mark heap next pointer right) :
    left.next=right.next ∧ left.root=right.root := by
  obtain ⟨v,visitLeft,countLeft,rootLeft⟩:=logical_gc_visit first
  obtain ⟨w,visitRight,countRight,rootRight⟩:=logical_gc_visit second
  have same:=visit_unique visitLeft visitRight
  subst w
  have count : left.next=right.next := countLeft.trans countRight.symm
  exact ⟨count,by rw [rootLeft,rootRight,count]⟩

/-- Only the destination allocation region is fresh. Source pointers below
    mark may be opaque, missing or cyclic. -/
def FreshFrom (heap : Heap) (next : Nat) : Prop :=
  ∀ address, next≤address → heap address=none

private theorem fresh_write {heap : Heap} {next : Nat} {cell : Cell}
    (fresh : FreshFrom heap next) : FreshFrom (write heap next cell) (next+1) := by
  intro address bound
  have different : address≠next := by omega
  simpa only [write,ite_eq_right different] using fresh address (by omega)

/-- Every finite visited source shape executes the car-first copier with
    sufficient depth fuel and a fresh destination region. Exact frontier/root
    and freshness are conclusions, with no future copy run assumed. -/
theorem copy_from_visit {src : Heap} {mark : Nat} {pointer : Ptr} {shape : Shape}
    (visited : Visit src mark pointer shape) :
    ∀ fuel heap next, shape.depth<fuel → FreshFrom heap next → mark≤next →
      ∃ result, copy src mark fuel heap next pointer=some result ∧
        result.next=next+shape.cells ∧ result.root=shape.rootAt result.next ∧
        FreshFrom result.heap result.next := by
  induction visited with
  | atom s =>
    intro fuel heap next depth fresh order
    cases fuel with
    | zero => simp only [Shape.depth] at depth;omega
    | succ fuel => exact ⟨⟨heap,next,.atom s⟩,rfl,rfl,rfl,fresh⟩
  | old a bound =>
    intro fuel heap next depth fresh order
    cases fuel with
    | zero => simp only [Shape.depth] at depth;omega
    | succ fuel => exact ⟨⟨heap,next,.cell a⟩,by simp only [copy,ite_eq_left bound],rfl,rfl,fresh⟩
  | @node a p q v w old found head tail ihHead ihTail =>
    intro fuel heap next depth fresh order
    cases fuel with
    | zero => omega
    | succ fuel =>
      have headDepth : v.depth<fuel := by simp only [Shape.depth] at depth;have h:=Nat.le_max_left v.depth w.depth;omega
      have tailDepth : w.depth<fuel := by simp only [Shape.depth] at depth;have h:=Nat.le_max_right v.depth w.depth;omega
      obtain ⟨rp,headRun,headCount,headRoot,headFresh⟩:=ihHead fuel heap next headDepth fresh order
      have orderHead : mark≤rp.next := by omega
      obtain ⟨rq,tailRun,tailCount,tailRoot,tailFresh⟩:=ihTail fuel rp.heap rp.next tailDepth headFresh orderHead
      have ready : rq.heap rq.next=none ∧ mark≤rq.next := ⟨tailFresh _ (Nat.le_refl _),by omega⟩
      refine ⟨⟨write rq.heap rq.next (rp.root,rq.root),rq.next+1,.cell rq.next⟩,?_,?_,?_,fresh_write tailFresh⟩
      · simp only [copy,ite_eq_right (show ¬a<mark by omega),found,headRun,tailRun,ite_eq_left ready]
      · simp only [Shape.cells];omega
      · simp only [Shape.rootAt,Nat.add_sub_cancel]

/-- Any finite mixed-order logical GC constructs a finite car-first copy
    with identical allocation frontier and root identity. Heap equality is
    deliberately not claimed; recursive heap correspondence remains separate. -/
theorem mixed_gc_has_finite_car_first {src heap : Heap} {mark next : Nat} {pointer : Ptr}
    {mixed : CopyResult} (source : LogicalGc src mark heap next pointer mixed)
    (fresh : FreshFrom heap next) (order : mark≤next) :
    ∃ fuel result, copy src mark fuel heap next pointer=some result ∧
      result.next=mixed.next ∧ result.root=mixed.root ∧ FreshFrom result.heap result.next := by
  obtain ⟨shape,visited,count,root⟩:=logical_gc_visit source
  obtain ⟨result,run,count',root',fresh'⟩:=copy_from_visit visited (shape.depth+1) heap next (by omega) fresh order
  have same : result.next=mixed.next := count'.trans count.symm
  exact ⟨shape.depth+1,result,run,same,by rw [root',root,same],fresh'⟩

/-- Original mixed HeapCollect has a finite car-first counterpart with the
    same compacted frontier and root. Unvisited old pointers need no liveness
    or represented tree; compacted heap identity is not asserted. -/
theorem heap_collect_has_finite_car_first {src out : Heap} {mark base next : Nat} {pointer root : Ptr}
    (source : C.HeapCollect mark src base pointer out next root)
    (fresh : FreshFrom src base) (order : mark≤base) :
    ∃ fuel result, copy src mark fuel src base pointer=some result ∧
      next=mark+(result.next-base) ∧ root=mapPtr (C.renumber mark base) result.root := by
  cases source with
  | run logical =>
    obtain ⟨fuel,result,run,count,root⟩:=mixed_gc_has_finite_car_first logical fresh order
    exact ⟨fuel,result,run,by rw [count],by rw [root.1]⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.visit_unique
#print axioms SectorLisp.WasmBridge.RawGcBoundary.logical_gc_visit
#print axioms SectorLisp.WasmBridge.RawGcBoundary.logical_gc_frontier_root_unique
#print axioms SectorLisp.WasmBridge.RawGcBoundary.copy_from_visit
#print axioms SectorLisp.WasmBridge.RawGcBoundary.mixed_gc_has_finite_car_first
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_collect_has_finite_car_first
