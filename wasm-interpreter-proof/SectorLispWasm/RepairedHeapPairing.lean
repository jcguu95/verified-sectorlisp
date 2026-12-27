import SectorLispWasm.RepairedRawMixedApplication
import SectorLispWasm.BindingCost

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader

/-- Heap correspondence for recursive callers after mixed GC. The current
    frontiers agree; every future allocation address is fixed. Existing cells
    may occupy different addresses and retain their exact paired fields. -/
structure HeapPairing (left right : Lisp.State) (sigma : Nat → Nat) : Prop where
  nextEq : left.next=right.next
  bijective : Function.Injective sigma ∧ Function.Surjective sigma
  future : ∀ address, left.next≤address → sigma address=address
  fields : ∀ address p q, (left.heap address=some (p,q)) ↔
    right.heap (sigma address)=some (mapPtr sigma p,mapPtr sigma q)

private theorem map_comp (sigma tau : Nat → Nat) (pointer : Ptr) :
    mapPtr tau (mapPtr sigma pointer)=mapPtr (tau ∘ sigma) pointer := by
  cases pointer <;> rfl

private theorem map_injective {sigma : Nat → Nat} (injective : Function.Injective sigma) :
    Function.Injective (mapPtr sigma) := by
  intro p q same
  cases p <;> cases q <;> simp only [mapPtr,Ptr.atom.injEq,Ptr.cell.injEq] at same ⊢
  · exact same
  · cases same
  · cases same
  · exact injective same

/-- Identity pairing preserves the complete heap, including absent cells. -/
theorem heap_pairing_refl (st : Lisp.State) : HeapPairing st st id := by
  refine ⟨rfl,⟨fun _ _ h=>h,fun address=>⟨address,rfl⟩⟩,fun _ _=>rfl,?_⟩
  intro address p q
  cases p <;> cases q <;> rfl

/-- Compose successive actual heap bijections without resetting earlier
    relocated cells. Future allocation identity is retained at the frontier. -/
theorem heap_pairing_trans {left middle right : Lisp.State} {sigma tau : Nat → Nat}
    (first : HeapPairing left middle sigma) (second : HeapPairing middle right tau) :
    HeapPairing left right (tau ∘ sigma) := by
  refine ⟨first.nextEq.trans second.nextEq,⟨fun a b same=>first.bijective.1 (second.bijective.1 same),fun address=>by
    obtain ⟨middle,hm⟩:=second.bijective.2 address
    obtain ⟨original,ho⟩:=first.bijective.2 middle
    exact ⟨original,by simp only [Function.comp_apply,ho,hm]⟩⟩,?_,?_⟩
  · intro address bound
    change tau (sigma address)=address
    rw [first.future address bound,second.future address (by rwa [←first.nextEq])]
  · intro address p q
    simpa only [Function.comp_apply,map_comp] using
      (first.fields address p q).trans (second.fields (sigma address) (mapPtr sigma p) (mapPtr sigma q))

/-- Selected source heap fetches have their exact paired pointer fields.
    NIL/atomic fetch failure is preserved; no atomic-field map is substituted. -/
theorem heap_pairing_fetch {left right : Lisp.State} {sigma : Nat → Nat}
    (paired : HeapPairing left right sigma) (pointer p q : Ptr) :
    (Lisp.fetch left.heap pointer=some (p,q)) ↔
      Lisp.fetch right.heap (mapPtr sigma pointer)=some (mapPtr sigma p,mapPtr sigma q) := by
  cases pointer with
  | atom => simp [Lisp.fetch,mapPtr]
  | cell address => exact paired.fields address p q

/-- Actual next-address allocation extends both heaps with paired fields and
    keeps the same bijection. No freshness, global width or liveness duty is
    invented; existing writes are handled exactly on both sides. -/
theorem heap_pairing_alloc {left right : Lisp.State} {sigma : Nat → Nat}
    (paired : HeapPairing left right sigma) (head tail : Ptr) :
    HeapPairing (Lisp.alloc left head tail)
      (Lisp.alloc right (mapPtr sigma head) (mapPtr sigma tail)) sigma := by
  have nextFixed:=paired.future left.next (Nat.le_refl _)
  have injective:=map_injective paired.bijective.1
  refine ⟨by simp only [Lisp.alloc,paired.nextEq],paired.bijective,?_,?_⟩
  · intro address bound
    exact paired.future address (by change left.next+1≤address at bound;omega)
  · intro address p q
    by_cases same : address=left.next
    · subst address
      simp only [Lisp.alloc,write,ite_true,nextFixed,←paired.nextEq,Option.some.injEq,Prod.mk.injEq]
      exact ⟨fun h=>⟨congrArg (mapPtr sigma) h.1,congrArg (mapPtr sigma) h.2⟩,
        fun h=>⟨injective h.1,injective h.2⟩⟩
    · have different : sigma address≠right.next := by
        intro equal
        apply same
        apply paired.bijective.1
        exact equal.trans (paired.nextEq.symm.trans nextFixed.symm)
      simpa only [Lisp.alloc,write,ite_eq_right same,ite_eq_right different] using paired.fields address p q

/-- Every finite association lookup follows corresponding environment cells
    at the same exact cost. Pointer inequality is derived from the bijection. -/
theorem heap_pairing_assoc {left right : Lisp.State} {sigma : Nat → Nat}
    (paired : HeapPairing left right sigma) {key environment result : Ptr} {cost : Nat}
    (source : AssocCost left.heap key environment result cost) :
    AssocCost right.heap (mapPtr sigma key) (mapPtr sigma environment) (mapPtr sigma result) cost := by
  induction source with
  | hit environmentFound bindingFound =>
    exact .hit ((heap_pairing_fetch paired _ _ _).mp environmentFound)
      ((heap_pairing_fetch paired _ _ _).mp bindingFound)
  | miss environmentFound bindingFound different child ih =>
    exact .miss ((heap_pairing_fetch paired _ _ _).mp environmentFound)
      ((heap_pairing_fetch paired _ _ _).mp bindingFound)
      (fun same=>different (map_injective paired.bijective.1 same)) ih

/-- Every finite parameter-binding derivation performs both actual allocations
    at matching future addresses, preserving exact cost, returned environment
    and the complete final heap pairing. This supplies anonymous-Apply's source
    binding transport, not a machine-run or full all18 theorem. -/
theorem heap_pairing_pairlis {left : Lisp.State} {parameters arguments environment result : Ptr} {out : Lisp.State}
    {cost : Nat} (source : PairlisCost left parameters arguments environment out result cost)
    {right : Lisp.State} {sigma : Nat → Nat} (paired : HeapPairing left right sigma) :
    ∃ target, PairlisCost right (mapPtr sigma parameters) (mapPtr sigma arguments) (mapPtr sigma environment)
      target (mapPtr sigma result) cost ∧ HeapPairing out target sigma := by
  induction source generalizing right with
  | nil st arguments environment => exact ⟨right,.nil right _ _,paired⟩
  | @binding st out parameters arguments environment p ps q qs result cost first second child ih =>
    have firstPair:=heap_pairing_alloc paired p q
    have secondPair:=heap_pairing_alloc firstPair (.cell st.next) environment
    have fixed:=paired.future st.next (Nat.le_refl _)
    have fixedNext:=paired.future (st.next+1) (by omega)
    have bindingPointer : mapPtr sigma (.cell st.next)=.cell right.next := by
      rw [mapPtr,fixed,paired.nextEq]
    have environmentPointer : mapPtr sigma (.cell (st.next+1))=.cell (right.next+1) := by
      rw [mapPtr,fixedNext,paired.nextEq]
    rw [bindingPointer] at secondPair
    obtain ⟨target,tail,targetPair⟩:=ih secondPair
    rw [environmentPointer] at tail
    exact ⟨target,.binding ((heap_pairing_fetch paired _ _ _).mp first)
      ((heap_pairing_fetch paired _ _ _).mp second) tail,targetPair⟩

/-- The actual mixed-GC root/field match gives the recursive HeapPairing
    directly. Subsequent allocations and association/binding paths can now
    share the same nontrivial old-cell permutation; roots are paired exactly. -/
theorem mixed_collection_heap_pairing {mark leftNext rightNext : Nat} {leftHeap rightHeap : Heap}
    {leftRoot rightRoot : Ptr}
    (matched : MixedCollectionMatch mark leftHeap leftNext leftRoot rightHeap rightNext rightRoot) :
    ∃ sigma, HeapPairing ⟨leftHeap,leftNext⟩ ⟨rightHeap,rightNext⟩ sigma ∧ mapPtr sigma leftRoot=rightRoot := by
  obtain ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,root,fields⟩:=matched
  refine ⟨relocate leftPlan rightPlan mark,⟨leftCount.trans rightCount.symm,
    ⟨relocate_injective leftPlan rightPlan mark,relocate_surjective leftPlan rightPlan mark⟩,?_,fields⟩,root⟩
  intro address bound
  exact relocate_outside leftPlan rightPlan mark address (Or.inr (by simpa only [leftCount] using bound))

/-- A bijection fixing every address beyond the current frontier preserves
    every later old-prefix cut. This carries the caller's saved GC mark through
    allocations without assuming that old physical addresses are identical. -/
theorem heap_pairing_cut {left right : Lisp.State} {sigma : Nat → Nat}
    (paired : HeapPairing left right sigma) {mark : Nat} (lower : left.next≤mark) (address : Nat) :
    sigma address<mark ↔ address<mark := by
  constructor
  · intro old
    by_cases below : address<mark
    · exact below
    have fixed:=paired.future address (by omega)
    rw [fixed] at old
    omega
  · intro old
    by_cases below : sigma address<mark
    · exact below
    have fixed:=paired.future (sigma address) (by omega)
    have same : sigma address=address := paired.bijective.1 fixed
    omega

/-- Two-sided heap pairing carries old-prefix closure through any preserved
    cut, including a saved caller mark below the current allocation frontier.
    No equality of old physical layouts or condition on unused atomic fields
    is imposed. The cut is retained explicitly for recursive GC integration. -/
theorem heap_pairing_closed {left right : Lisp.State} {sigma : Nat → Nat}
    (paired : HeapPairing left right sigma) {mark : Nat}
    (cut : ∀ address, sigma address<mark ↔ address<mark)
    (closed : OldClosed left.heap mark) : OldClosed right.heap mark := by
  intro address p q old found
  obtain ⟨original,addressEq⟩:=paired.bijective.2 address
  have oldOriginal : original<mark := (cut original).mp (by rwa [addressEq])
  have pointerPreimage (pointer : Ptr) : ∃ original, mapPtr sigma original=pointer := by
    cases pointer with
    | atom symbol => exact ⟨.atom symbol,rfl⟩
    | cell index =>
      obtain ⟨source,same⟩:=paired.bijective.2 index
      exact ⟨.cell source,by simp only [mapPtr,same]⟩
  obtain ⟨head,headEq⟩:=pointerPreimage p
  obtain ⟨tail,tailEq⟩:=pointerPreimage q
  have originalFound : left.heap original=some (head,tail) :=
    (paired.fields original head tail).mpr (by simpa only [addressEq,headEq,tailEq] using found)
  obtain ⟨headOld,tailOld⟩:=closed original head tail oldOriginal originalFound
  have mappedOld (pointer : Ptr) (old : OldPtr mark pointer) : OldPtr mark (mapPtr sigma pointer) := by
    cases pointer with
    | atom => trivial
    | cell index => exact (cut index).mpr old
  exact ⟨by rw [←headEq];exact mappedOld head headOld,by rw [←tailEq];exact mappedOld tail tailOld⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_refl
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_trans
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_fetch
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_alloc
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_assoc
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_pairlis
#print axioms SectorLisp.WasmBridge.RawGcBoundary.mixed_collection_heap_pairing
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_cut
#print axioms SectorLisp.WasmBridge.RawGcBoundary.heap_pairing_closed
