import SectorLispWasm.RepairedHeapPairing

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader

/-- Two-sided pairing preserves absent heap cells, not just defined fields.
    This supplies the actual executable copy allocation-freshness guard. -/
theorem heap_pairing_empty {left right : Lisp.State} {sigma : Nat → Nat}
    (paired : HeapPairing left right sigma) (address : Nat) :
    left.heap address=none ↔ right.heap (sigma address)=none := by
  have preimage (pointer : Ptr) : ∃ original, mapPtr sigma original=pointer := by
    cases pointer with
    | atom symbol => exact ⟨.atom symbol,rfl⟩
    | cell index =>
      obtain ⟨source,same⟩:=paired.bijective.2 index
      exact ⟨.cell source,by simp only [mapPtr,same]⟩
  constructor
  · intro empty
    cases found : right.heap (sigma address) with
    | none => rfl
    | some cell =>
      rcases cell with ⟨p,q⟩
      obtain ⟨head,headEq⟩:=preimage p
      obtain ⟨tail,tailEq⟩:=preimage q
      have source:=(paired.fields address head tail).mpr (by simpa only [headEq,tailEq] using found)
      rw [empty] at source
      cases source
  · intro empty
    cases found : left.heap address with
    | none => rfl
    | some cell =>
      rcases cell with ⟨p,q⟩
      have target:=(paired.fields address p q).mp found
      rw [empty] at target
      cases target

/-- Every finite original logical copy, including both recursive orders,
    runs over paired immutable sources and paired destination heaps at the
    exact same cost. Each actual write and returned root is paired; the saved
    mark cut is explicit, rather than inferred from a later frontier. No
    target copy/run/result, width, tree representation or liveness is a premise. -/
theorem paired_logical_copy_cost {src targetSrc : Heap} {base mark : Nat} {sigma : Nat → Nat}
    (sourcePair : HeapPairing ⟨src,base⟩ ⟨targetSrc,base⟩ sigma)
    (cut : ∀ address, sigma address<mark ↔ address<mark)
    {heap : Heap} {next cost : Nat} {pointer : Ptr} {result : CopyResult}
    (source : LogicalGcCost src mark heap next pointer result cost)
    {destination : Lisp.State} (destinationPair : HeapPairing ⟨heap,next⟩ destination sigma) :
    ∃ target, LogicalGcCost targetSrc mark destination.heap destination.next (mapPtr sigma pointer) target cost ∧
      HeapPairing ⟨result.heap,result.next⟩ ⟨target.heap,target.next⟩ sigma ∧
      target.root=mapPtr sigma result.root := by
  induction source generalizing destination with
  | atom heap next symbol => exact ⟨⟨destination.heap,destination.next,.atom symbol⟩,.atom _ _ _,destinationPair,rfl⟩
  | old heap next address old =>
    exact ⟨⟨destination.heap,destination.next,.cell (sigma address)⟩,
      .old _ _ _ ((cut address).mpr old),destinationPair,rfl⟩
  | @carFirst heap next address p q rp rq firstCost secondCost bound found first second ihFirst ihSecond =>
    obtain ⟨targetP,copyP,pairP,rootP⟩:=ihFirst destinationPair
    obtain ⟨targetQ,copyQ,pairQ,rootQ⟩:=ihSecond pairP
    have fields : targetSrc (sigma address)=some (mapPtr sigma p,mapPtr sigma q) := (sourcePair.fields address p q).mp found
    have paired:=heap_pairing_alloc pairQ rp.root rq.root
    rw [←rootP,←rootQ] at paired
    have root : Ptr.cell targetQ.next=mapPtr sigma (.cell rq.next) := by
      rw [mapPtr,pairQ.future rq.next (Nat.le_refl _)]
      exact congrArg Ptr.cell pairQ.nextEq.symm
    exact ⟨⟨write targetQ.heap targetQ.next (targetP.root,targetQ.root),targetQ.next+1,.cell targetQ.next⟩,
      .carFirst (by have cuts:=cut address;omega) fields copyP copyQ,paired,root⟩
  | @cdrFirst heap next address p q rp rq firstCost secondCost bound found second first ihSecond ihFirst =>
    obtain ⟨targetQ,copyQ,pairQ,rootQ⟩:=ihSecond destinationPair
    obtain ⟨targetP,copyP,pairP,rootP⟩:=ihFirst pairQ
    have fields : targetSrc (sigma address)=some (mapPtr sigma p,mapPtr sigma q) := (sourcePair.fields address p q).mp found
    have paired:=heap_pairing_alloc pairP rp.root rq.root
    rw [←rootP,←rootQ] at paired
    have root : Ptr.cell targetP.next=mapPtr sigma (.cell rp.next) := by
      rw [mapPtr,pairP.future rp.next (Nat.le_refl _)]
      exact congrArg Ptr.cell pairP.nextEq.symm
    exact ⟨⟨write targetP.heap targetP.next (targetP.root,targetQ.root),targetP.next+1,.cell targetP.next⟩,
      .cdrFirst (by have cuts:=cut address;omega) fields copyQ copyP,paired,root⟩

/-- The same full pairing holds for every original uncosted logical copy.
    Its own finite derivation supplies the cost certificate; no target copy
    or explicit source-cost annotation is assumed. Both orders are retained. -/
theorem paired_logical_copy {src targetSrc : Heap} {base mark : Nat} {sigma : Nat → Nat}
    (sourcePair : HeapPairing ⟨src,base⟩ ⟨targetSrc,base⟩ sigma)
    (cut : ∀ address, sigma address<mark ↔ address<mark)
    {heap : Heap} {next : Nat} {pointer : Ptr} {result : CopyResult}
    (source : LogicalGc src mark heap next pointer result)
    {destination : Lisp.State} (destinationPair : HeapPairing ⟨heap,next⟩ destination sigma) :
    ∃ target, LogicalGc targetSrc mark destination.heap destination.next (mapPtr sigma pointer) target ∧
      HeapPairing ⟨result.heap,result.next⟩ ⟨target.heap,target.next⟩ sigma ∧
      target.root=mapPtr sigma result.root := by
  obtain ⟨cost,costed⟩:=logical_gc_cost_exists source
  obtain ⟨target,copy,paired,root⟩:=paired_logical_copy_cost sourcePair cut costed destinationPair
  exact ⟨target,logical_gc_cost_erases copy,paired,root⟩

/-- The actual fuel-bounded executable copy succeeds over paired sources
    and destinations with the same recursion fuel. Missing/freshness guards
    are checked, both actual writes and the complete returned heap/root are
    constructed. The native's fixed car-first traversal is retained here;
    the original mixed logical orders remain in paired_logical_copy_cost. -/
theorem paired_executable_copy {src targetSrc : Heap} {base mark fuel : Nat} {sigma : Nat → Nat}
    (sourcePair : HeapPairing ⟨src,base⟩ ⟨targetSrc,base⟩ sigma)
    (cut : ∀ address, sigma address<mark ↔ address<mark)
    {heap : Heap} {next : Nat} {pointer : Ptr} {result : CopyResult}
    (source : copy src mark fuel heap next pointer=some result)
    {destination : Lisp.State} (destinationPair : HeapPairing ⟨heap,next⟩ destination sigma) :
    ∃ target, copy targetSrc mark fuel destination.heap destination.next (mapPtr sigma pointer)=some target ∧
      HeapPairing ⟨result.heap,result.next⟩ ⟨target.heap,target.next⟩ sigma ∧
      target.root=mapPtr sigma result.root := by
  induction fuel generalizing heap next pointer result destination with
  | zero => simp [copy] at source
  | succ fuel ih =>
    cases pointer with
    | atom symbol =>
      simp only [copy,Option.some.injEq] at source
      cases source
      exact ⟨⟨destination.heap,destination.next,.atom symbol⟩,rfl,destinationPair,rfl⟩
    | cell address =>
      by_cases old : address<mark
      · simp only [copy,ite_eq_left old,Option.some.injEq] at source
        cases source
        exact ⟨⟨destination.heap,destination.next,.cell (sigma address)⟩,
          by simp only [copy,mapPtr,ite_eq_left ((cut address).mpr old)],destinationPair,rfl⟩
      · have targetOld : ¬sigma address<mark := fun below=>old ((cut address).mp below)
        cases found : src address with
        | none => simp [copy,old,found] at source
        | some cell =>
          rcases cell with ⟨p,q⟩
          cases first : copy src mark fuel heap next p with
          | none => simp [copy,old,found,first] at source
          | some rp =>
            cases second : copy src mark fuel rp.heap rp.next q with
            | none => simp [copy,old,found,first,second] at source
            | some rq =>
              by_cases fresh : rq.heap rq.next=none ∧ mark≤rq.next
              · simp only [copy,ite_eq_right old,found,first,second,ite_eq_left fresh,Option.some.injEq] at source
                cases source
                obtain ⟨targetP,copyP,pairP,rootP⟩:=ih first destinationPair
                obtain ⟨targetQ,copyQ,pairQ,rootQ⟩:=ih second pairP
                have fields : targetSrc (sigma address)=some (mapPtr sigma p,mapPtr sigma q) := (sourcePair.fields address p q).mp found
                have actualQ : copy targetSrc mark fuel targetP.heap targetP.next (mapPtr sigma q)=some targetQ := copyQ
                have fixed:=pairQ.future rq.next (Nat.le_refl _)
                have nextEq : rq.next=targetQ.next := pairQ.nextEq
                have empty:=(heap_pairing_empty pairQ rq.next).mp fresh.1
                rw [fixed,nextEq] at empty
                have targetFresh : targetQ.heap targetQ.next=none ∧ mark≤targetQ.next := ⟨empty,by omega⟩
                have paired:=heap_pairing_alloc pairQ rp.root rq.root
                rw [←rootP,←rootQ] at paired
                have root : Ptr.cell targetQ.next=mapPtr sigma (.cell rq.next) := by
                  rw [mapPtr,fixed,nextEq]
                exact ⟨⟨write targetQ.heap targetQ.next (targetP.root,targetQ.root),targetQ.next+1,.cell targetQ.next⟩,
                  by
                    change copy targetSrc mark (fuel+1) destination.heap destination.next (.cell (sigma address))=some _
                    simp only [copy,ite_eq_right targetOld,fields,copyP,actualQ,ite_eq_left targetFresh],paired,root⟩
              · simp [copy,old,found,first,second,fresh] at source

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_empty
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_logical_copy_cost
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_logical_copy
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_executable_copy
