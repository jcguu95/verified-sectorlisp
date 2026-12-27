import SectorLispWasm.RepairedPairedLogicalCopy

namespace SectorLisp.WasmBridge.RawGcBoundary

/-- Preserve the old permutation and fix the compacted suffix. -/
def compactPairMap (mark : Nat) (sigma : Nat → Nat) (address : Nat) : Nat :=
  if address<mark then sigma address else address

/-- A preserved old cut makes the patched compaction map a full bijection. -/
theorem compact_pair_map_bijective {mark : Nat} {sigma : Nat → Nat}
    (bijective : Function.Injective sigma ∧ Function.Surjective sigma)
    (cut : ∀ address, sigma address<mark ↔ address<mark) :
    Function.Injective (compactPairMap mark sigma) ∧ Function.Surjective (compactPairMap mark sigma) := by
  constructor
  · intro a b same
    by_cases oldA : a<mark <;> by_cases oldB : b<mark
    · simp only [compactPairMap,ite_eq_left oldA,ite_eq_left oldB] at same
      exact bijective.1 same
    · simp only [compactPairMap,ite_eq_left oldA,ite_eq_right oldB] at same
      have below:=(cut a).mpr oldA
      omega
    · simp only [compactPairMap,ite_eq_right oldA,ite_eq_left oldB] at same
      have below:=(cut b).mpr oldB
      omega
    · simpa only [compactPairMap,ite_eq_right oldA,ite_eq_right oldB] using same
  · intro address
    by_cases old : address<mark
    · obtain ⟨original,same⟩:=bijective.2 address
      have below : original<mark := (cut original).mp (by rwa [same])
      exact ⟨original,by simp only [compactPairMap,ite_eq_left below,same]⟩
    · exact ⟨address,by simp only [compactPairMap,ite_eq_right old]⟩

private theorem map_ptr_injective {sigma : Nat → Nat} (injective : Function.Injective sigma) :
    Function.Injective (mapPtr sigma) := by
  intro p q same
  cases p <;> cases q <;> simp only [mapPtr,Ptr.atom.injEq,Ptr.cell.injEq] at same ⊢
  · exact same
  · cases same
  · cases same
  · exact injective same

/-- Old closed fields keep their original permutation after compaction. -/
theorem compact_pair_map_old {mark : Nat} {sigma : Nat → Nat} {pointer : Ptr}
    (old : OldPtr mark pointer) : mapPtr (compactPairMap mark sigma) pointer=mapPtr sigma pointer := by
  cases pointer with
  | atom => rfl
  | cell address =>
    change address<mark at old
    simp only [mapPtr,compactPairMap,ite_eq_left old]

/-- Renumbering commutes with the patched pairing on old or copied references.
    Evaluation garbage is excluded by the actual copy reference invariant. -/
theorem compact_pair_renumber {mark base next : Nat} {sigma : Nat → Nat}
    (cut : ∀ address, sigma address<mark ↔ address<mark)
    (fixed : ∀ address, base≤address → sigma address=address)
    {pointer : Ptr} (allowed : C.Allowed mark base next pointer) :
    mapPtr (C.renumber mark base) (mapPtr sigma pointer)=
      mapPtr (compactPairMap mark sigma) (mapPtr (C.renumber mark base) pointer) := by
  cases pointer with
  | atom => rfl
  | cell address =>
    change address<mark ∨ (base≤address ∧ address<next) at allowed
    by_cases old : address<mark
    · simp only [mapPtr,C.renumber,ite_eq_left old,ite_eq_left ((cut address).mpr old),
        compactPairMap]
    · have fresh : base≤address ∧ address<next := allowed.resolve_left old
      rw [show mapPtr sigma (.cell address)=.cell address by simp only [mapPtr,fixed address fresh.1]]
      simp only [mapPtr,C.renumber,ite_eq_right old,compactPairMap,
        ite_eq_right (show ¬mark+(address-base)<mark by omega)]

/-- Compact the complete paired heaps, retaining old closed fields and actual
    copied-region fields. The output suffix uses identity while old cells keep
    the original permutation. No physical equality or global width is assumed. -/
theorem paired_compact_heap {left right : Lisp.State} {mark base count : Nat} {sigma : Nat → Nat}
    (paired : HeapPairing left right sigma)
    (cut : ∀ address, sigma address<mark ↔ address<mark)
    (fixed : ∀ address, base≤address → sigma address=address)
    (closed : OldClosed left.heap mark)
    (region : ∀ address p q, base≤address → address<base+count → left.heap address=some (p,q) →
      C.Allowed mark base (base+count) p ∧ C.Allowed mark base (base+count) q) :
    HeapPairing ⟨C.compactHeap left.heap mark base count,mark+count⟩
      ⟨C.compactHeap right.heap mark base count,mark+count⟩ (compactPairMap mark sigma) := by
  have bijective:=compact_pair_map_bijective paired.bijective cut
  have cells (address : Nat) :
      C.compactHeap right.heap mark base count (compactPairMap mark sigma address)=
        (C.compactHeap left.heap mark base count address).map (C.mapCell (compactPairMap mark sigma)) := by
    by_cases old : address<mark
    · have targetOld:=(cut address).mpr old
      simp only [compactPairMap,ite_eq_left old,C.compactHeap_old _ _ _ _ _ targetOld,
        C.compactHeap_old _ _ _ _ _ old]
      cases found : left.heap address with
      | none =>
        have empty:=(heap_pairing_empty paired address).mp found
        simpa only [Option.map_none] using empty
      | some cell =>
        rcases cell with ⟨p,q⟩
        have fields:=(paired.fields address p q).mp found
        have bounds:=closed address p q old found
        simpa only [Option.map_some,C.mapCell,compact_pair_map_old bounds.1,compact_pair_map_old bounds.2] using fields
    · have patched : compactPairMap mark sigma address=address := by simp only [compactPairMap,ite_eq_right old]
      rw [patched]
      by_cases bound : address<mark+count
      · have indexLower : base≤base+(address-mark) := by omega
        have indexUpper : base+(address-mark)<base+count := by omega
        have indexFixed:=fixed _ indexLower
        simp only [C.compactHeap,ite_eq_right old,ite_eq_left bound]
        cases found : left.heap (base+(address-mark)) with
        | none =>
          have empty:=(heap_pairing_empty paired _).mp found
          rw [indexFixed] at empty
          simp only [empty,Option.map_none]
        | some cell =>
          rcases cell with ⟨p,q⟩
          have fields:=(paired.fields _ p q).mp found
          rw [indexFixed] at fields
          have bounds:=region _ p q indexLower indexUpper found
          simp only [fields,Option.map_some,C.mapCell]
          rw [compact_pair_renumber cut fixed bounds.1,compact_pair_renumber cut fixed bounds.2]
      · simp only [C.compactHeap,ite_eq_right old,ite_eq_right bound,Option.map_none]
  refine ⟨rfl,bijective,?_,?_⟩
  · intro address lower
    change mark+count≤address at lower
    simp only [compactPairMap,ite_eq_right (show ¬address<mark by omega)]
  · intro address p q
    change C.compactHeap left.heap mark base count address=some (p,q) ↔
      C.compactHeap right.heap mark base count (compactPairMap mark sigma address)=
        some (mapPtr (compactPairMap mark sigma) p,mapPtr (compactPairMap mark sigma) q)
    rw [cells]
    constructor
    · intro found
      simp only [found,Option.map_some,C.mapCell]
    · intro found
      cases original : C.compactHeap left.heap mark base count address with
      | none => simp only [original,Option.map_none] at found;cases found
      | some cell =>
        rcases cell with ⟨u,v⟩
        have same : (mapPtr (compactPairMap mark sigma) u,mapPtr (compactPairMap mark sigma) v)=
            (mapPtr (compactPairMap mark sigma) p,mapPtr (compactPairMap mark sigma) q) := by
          simpa only [original,Option.map_some,C.mapCell,Option.some.injEq] using found
        have head:=(map_ptr_injective bijective.1) (congrArg Prod.fst same)
        have tail:=(map_ptr_injective bijective.1) (congrArg Prod.snd same)
        cases head;cases tail;rfl

/-- Actual layout references are old or in the copied occurrence interval. -/
theorem resolved_ref_allowed {shape : Shape} (plan : Plan shape) (mark base : Nat) {ref : Ref}
    (valid : ref.Valid mark shape.cells) :
    C.Allowed mark base (base+shape.cells) (ref.resolve plan base) := by
  cases ref with
  | atom => trivial
  | old address => exact Or.inl valid
  | node index => exact Or.inr (plan_address_bounds plan base index valid)

/-- Every actual copied field satisfies the compaction reference invariant.
    Its layout is derived from both original logical traversal orders. -/
theorem laid_out_copied_fields {shape : Shape} {plan : Plan shape} {mark base : Nat}
    {heap : Heap} {root : Ptr} (layout : LaidOut mark heap base root plan) :
    ∀ address p q, base≤address → address<base+shape.cells → heap address=some (p,q) →
      C.Allowed mark base (base+shape.cells) p ∧ C.Allowed mark base (base+shape.cells) q := by
  intro address p q lower upper found
  have bound:=plan_index_bounds plan base address lower upper
  obtain ⟨u,z,canonical⟩:=node_fields_total shape (plan.index base address) bound
  have actual:=laid_out_node_fields layout _ _ _ canonical
  rw [plan_address_index plan base address lower upper] at actual
  have same : (p,q)=(u.resolve plan base,z.resolve plan base) := Option.some.inj (found.symm.trans actual)
  cases same
  obtain ⟨head,tail⟩:=node_fields_refs_valid (laid_out_old_bounds layout) canonical
  exact ⟨resolved_ref_allowed plan mark base head,resolved_ref_allowed plan mark base tail⟩

/-- The actual logical copy root also satisfies the same old-or-copied bound. -/
theorem laid_out_root_allowed {shape : Shape} {plan : Plan shape} {mark base : Nat}
    {heap : Heap} {root : Ptr} (layout : LaidOut mark heap base root plan) :
    C.Allowed mark base (base+shape.cells) root := by
  rw [←laid_out_root_reference layout]
  apply resolved_ref_allowed plan mark base
  simpa only [Nat.zero_add] using root_ref_valid shape mark 0 (laid_out_old_bounds layout)

/-- Every original costed collection transports paired source heaps, including
    both recursive orders and the real compaction. Exact cost, final frontier,
    complete heap pairing and mapped compacted root are constructed. The source
    old-prefix closure and saved mark cut are explicit; no target execution,
    result, tree representation, global width or liveness is a premise. -/
theorem paired_heap_collect_cost {src targetSrc heap : Heap} {mark base next cost : Nat}
    {sigma : Nat → Nat} {pointer root : Ptr}
    (sourcePair : HeapPairing ⟨src,base⟩ ⟨targetSrc,base⟩ sigma)
    (cut : ∀ address, sigma address<mark ↔ address<mark)
    (order : mark≤base) (closed : OldClosed src mark)
    (source : HeapCollectCost mark src base pointer heap next root cost) :
    ∃ targetHeap targetRoot,
      HeapCollectCost mark targetSrc base (mapPtr sigma pointer) targetHeap next targetRoot cost ∧
      HeapPairing ⟨heap,next⟩ ⟨targetHeap,next⟩ (compactPairMap mark sigma) ∧
      targetRoot=mapPtr (compactPairMap mark sigma) root := by
  cases source with
  | @run result cost copied =>
    obtain ⟨target,copiedTarget,pair,rootEq⟩:=paired_logical_copy_cost sourcePair cut copied sourcePair
    have logical:=logical_gc_cost_erases copied
    obtain ⟨shape,plan,visited,count,layout⟩:=logical_gc_allocation_layout logical
    have countEq : result.next-base=shape.cells := by omega
    have closedResult : OldClosed result.heap mark := by
      intro address p q old found
      have agree:=logical_gc_heap_frame logical address (Or.inl (show address<base by omega))
      exact closed address p q old (agree.symm.trans found)
    have fixed : ∀ address, base≤address → sigma address=address := sourcePair.future
    have finalPair:=paired_compact_heap (count:=result.next-base) pair cut fixed closedResult
      (by rw [countEq];exact laid_out_copied_fields layout)
    have nextEq : result.next=target.next := pair.nextEq
    have targetCost : HeapCollectCost mark targetSrc base (mapPtr sigma pointer)
        (C.compactHeap target.heap mark base (result.next-base)) (mark+(result.next-base))
        (mapPtr (C.renumber mark base) target.root) cost := by
      rw [nextEq]
      exact .run copiedTarget
    have compactRoot : mapPtr (C.renumber mark base) target.root=
        mapPtr (compactPairMap mark sigma) (mapPtr (C.renumber mark base) result.root) := by
      rw [rootEq]
      apply compact_pair_renumber (next:=base+shape.cells) cut fixed
      exact laid_out_root_allowed layout
    exact ⟨_,_,targetCost,finalPair,compactRoot⟩

/-- Every uncosted original collection supplies its own cost derivation and
    transports the real compacted heap/frontier/root under the patched map.
    Both original recursive orders and all old cell permutations are retained. -/
theorem paired_heap_collect {src targetSrc heap : Heap} {mark base next : Nat}
    {sigma : Nat → Nat} {pointer root : Ptr}
    (sourcePair : HeapPairing ⟨src,base⟩ ⟨targetSrc,base⟩ sigma)
    (cut : ∀ address, sigma address<mark ↔ address<mark)
    (order : mark≤base) (closed : OldClosed src mark)
    (source : C.HeapCollect mark src base pointer heap next root) :
    ∃ targetHeap targetRoot,
      C.HeapCollect mark targetSrc base (mapPtr sigma pointer) targetHeap next targetRoot ∧
      HeapPairing ⟨heap,next⟩ ⟨targetHeap,next⟩ (compactPairMap mark sigma) ∧
      targetRoot=mapPtr (compactPairMap mark sigma) root := by
  obtain ⟨cost,costed⟩:=heap_collect_cost_exists source
  obtain ⟨targetHeap,targetRoot,collected,pair,rootEq⟩:=paired_heap_collect_cost sourcePair cut order closed costed
  exact ⟨targetHeap,targetRoot,heap_collect_cost_erases collected,pair,rootEq⟩

/-- Every finite original mixed collection constructs a finite native car-first
    copy over the paired source heap. Compaction and the actual traversal-layout
    permutation compose into the complete output pairing and exact root match.
    No native copy/run/result is a premise; source freshness and old closure are
    the allocation invariants, not a represented-tree or global-width restriction. -/
theorem paired_heap_collect_finite_native {src targetSrc heap : Heap} {mark base next cost : Nat}
    {sigma : Nat → Nat} {pointer root : Ptr}
    (sourcePair : HeapPairing ⟨src,base⟩ ⟨targetSrc,base⟩ sigma)
    (cut : ∀ address, sigma address<mark ↔ address<mark)
    (order : mark≤base) (closed : OldClosed src mark) (fresh : FreshFrom src base)
    (source : HeapCollectCost mark src base pointer heap next root cost) :
    ∃ fuel result tau,
      copy targetSrc mark fuel targetSrc base (mapPtr sigma pointer)=some result ∧
      HeapPairing ⟨heap,next⟩
        ⟨C.compactHeap result.heap mark base (result.next-base),mark+(result.next-base)⟩ tau ∧
      mapPtr tau root=mapPtr (C.renumber mark base) result.root ∧ cost=1+3*(result.next-base) := by
  obtain ⟨targetHeap,targetRoot,targetCost,compacted,rootEq⟩:=
    paired_heap_collect_cost sourcePair cut order closed source
  have targetFresh : FreshFrom targetSrc base := by
    intro address lower
    have empty:=(heap_pairing_empty sourcePair address).mp (fresh address lower)
    have fixed:=sourcePair.future address lower
    simpa only [fixed] using empty
  have targetClosed:=heap_pairing_closed sourcePair cut closed
  obtain ⟨fuel,result,run,_,_⟩:=heap_collect_has_finite_car_first
    (heap_collect_cost_erases targetCost) targetFresh order
  obtain ⟨matched,ticks⟩:=mixed_finite_copy_match targetCost run order targetClosed
  obtain ⟨tau,paired,matchedRoot⟩:=mixed_collection_heap_pairing matched
  have composed:=heap_pairing_trans compacted paired
  have mapped : mapPtr (tau ∘ compactPairMap mark sigma) root=
      mapPtr tau (mapPtr (compactPairMap mark sigma) root) := by cases root <;> rfl
  exact ⟨fuel,result,tau ∘ compactPairMap mark sigma,run,composed,
    by rw [mapped,←rootEq];exact matchedRoot,ticks⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.compact_pair_map_bijective
#print axioms SectorLisp.WasmBridge.RawGcBoundary.compact_pair_map_old
#print axioms SectorLisp.WasmBridge.RawGcBoundary.compact_pair_renumber
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_compact_heap

#print axioms SectorLisp.WasmBridge.RawGcBoundary.resolved_ref_allowed
#print axioms SectorLisp.WasmBridge.RawGcBoundary.laid_out_copied_fields
#print axioms SectorLisp.WasmBridge.RawGcBoundary.laid_out_root_allowed
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_heap_collect_cost

#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_heap_collect

#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_heap_collect_finite_native
