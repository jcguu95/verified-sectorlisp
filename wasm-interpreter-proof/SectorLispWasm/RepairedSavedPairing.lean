import SectorLispWasm.RepairedPairedPrimitives

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- The current map retains every previously saved old-address mapping. -/
def SavedPairMap (mark : Nat) (sigma tau : Nat → Nat) : Prop :=
  ∀ address, address<mark → tau address=sigma address

/-- Saved mappings compose across successive child collections. -/
theorem saved_pair_map_trans {mark : Nat} {sigma tau rho : Nat → Nat}
    (first : SavedPairMap mark sigma tau) (second : SavedPairMap mark tau rho) :
    SavedPairMap mark sigma rho := by
  intro address old
  exact (second address old).trans (first address old)

/-- Every smaller saved prefix retains its original mapping. -/
theorem saved_pair_map_mono {lower upper : Nat} {sigma tau : Nat → Nat}
    (bound : lower≤upper) (saved : SavedPairMap upper sigma tau) : SavedPairMap lower sigma tau := by
  intro address old
  exact saved address (by omega)

/-- Opaque saved old pointers keep their exact mapped value, including atoms.
    Neither their heap allocation nor a represented tree is required. -/
theorem saved_pair_pointer {mark : Nat} {sigma tau : Nat → Nat}
    (saved : SavedPairMap mark sigma tau) {pointer : Ptr} (old : OldPtr mark pointer) :
    mapPtr tau pointer=mapPtr sigma pointer := by
  cases pointer with
  | atom => rfl
  | cell address =>
    change address<mark at old
    simp only [mapPtr,saved address old]

/-- A bijective old map and injective current map retain the saved cut.
    Continuity is explicit; a later current frontier alone cannot supply it. -/
theorem saved_pair_cut {mark : Nat} {sigma tau : Nat → Nat}
    (surjective : Function.Surjective sigma) (injective : Function.Injective tau)
    (cut : ∀ address, sigma address<mark ↔ address<mark)
    (saved : SavedPairMap mark sigma tau) (address : Nat) :
    tau address<mark ↔ address<mark := by
  constructor
  · intro below
    obtain ⟨original,same⟩:=surjective (tau address)
    have old : original<mark := (cut original).mp (by rwa [same])
    have matched : tau original=tau address := (saved original old).trans same
    have addressEq:=injective matched
    rwa [←addressEq]
  · intro old
    rw [saved address old]
    exact (cut address).mpr old

/-- The actual mixed-layout bijection fixes the entire old prefix as well as
    future addresses. This retains the property needed by saved native callers. -/
theorem mixed_collection_pairing_old {mark leftNext rightNext : Nat} {leftHeap rightHeap : Heap}
    {leftRoot rightRoot : Ptr}
    (matched : MixedCollectionMatch mark leftHeap leftNext leftRoot rightHeap rightNext rightRoot) :
    ∃ sigma, HeapPairing ⟨leftHeap,leftNext⟩ ⟨rightHeap,rightNext⟩ sigma ∧
      mapPtr sigma leftRoot=rightRoot ∧ (∀ address, address<mark → sigma address=address) := by
  obtain ⟨shape,leftPlan,rightPlan,leftCount,rightCount,leftLayout,rightLayout,root,fields⟩:=matched
  refine ⟨relocate leftPlan rightPlan mark,⟨leftCount.trans rightCount.symm,
    ⟨relocate_injective leftPlan rightPlan mark,relocate_surjective leftPlan rightPlan mark⟩,?_,fields⟩,root,?_⟩
  · intro address bound
    exact relocate_outside leftPlan rightPlan mark address (Or.inr (by simpa only [leftCount] using bound))
  · intro address old
    exact relocate_outside leftPlan rightPlan mark address (Or.inl old)

/-- Construct the finite native copy and full output pairing while retaining
    the incoming map below the saved mark. Both original recursive orders and
    all old permutations remain represented; no target copy/run is a premise. -/
theorem paired_heap_collect_native_saved {src targetSrc heap : Heap} {mark base next cost : Nat}
    {sigma : Nat → Nat} {pointer root : Ptr}
    (sourcePair : HeapPairing ⟨src,base⟩ ⟨targetSrc,base⟩ sigma)
    (cut : ∀ address, sigma address<mark ↔ address<mark)
    (order : mark≤base) (closed : OldClosed src mark) (fresh : FreshFrom src base)
    (source : HeapCollectCost mark src base pointer heap next root cost) :
    ∃ fuel result tau,
      copy targetSrc mark fuel targetSrc base (mapPtr sigma pointer)=some result ∧
      HeapPairing ⟨heap,next⟩
        ⟨C.compactHeap result.heap mark base (result.next-base),mark+(result.next-base)⟩ tau ∧
      mapPtr tau root=mapPtr (C.renumber mark base) result.root ∧ cost=1+3*(result.next-base) ∧ SavedPairMap mark sigma tau := by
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
  obtain ⟨tau,paired,matchedRoot,oldMap⟩:=mixed_collection_pairing_old matched
  have composed:=heap_pairing_trans compacted paired
  have mapped : mapPtr (tau ∘ compactPairMap mark sigma) root=
      mapPtr tau (mapPtr (compactPairMap mark sigma) root) := by cases root <;> rfl
  refine ⟨fuel,result,tau ∘ compactPairMap mark sigma,run,composed,
    by rw [mapped,←rootEq];exact matchedRoot,ticks,?_⟩
  intro address old
  change tau (compactPairMap mark sigma address)=sigma address
  rw [compactPairMap,ite_eq_left old,oldMap (sigma address) ((cut address).mpr old)]


/-- Complete native16 retains the saved old map alongside actual BrowserRun,
    full raw state/fuel/steps/growth/effects/input and original heap/root pairing.
    Actual RawInputs derive freshness; closure/cut/encoding/peak remain explicit. -/
theorem raw_paired_collect_saved {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {st : AssemblyLisp.EvalState} {src heap : Heap} {names : SourceNames} {ceiling : EvaluationCeiling}
    {fuel cost mark next : Nat} {pointer root : Ptr} {sigma : Nat → Nat}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory} {caller : Frame}
    {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordEvaluationInputs env bounds st [] cost ceiling names fuel steps pending hits s caller m w dynamic)
    (sourcePair : HeapPairing ⟨src,st.data.next⟩ st.data sigma)
    (cut : ∀ address, sigma address<mark ↔ address<mark)
    (order : mark≤st.data.next) (closed : OldClosed src mark)
    (source : HeapCollectCost mark src st.data.next pointer heap next root cost)
    (encoded : Encodable (mapPtr sigma pointer))
    (peak : st.data.next+(next-mark)≤ceiling.heap)
    (b : HostBindings) (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    ∃ tau targetHeap actions s' m' w',
      BrowserRun b actions
        ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord (mapPtr sigma pointer)),.basic (.call 16)],w⟩
        ⟨s',caller,[const32 (runtimeWord (mapPtr tau root))],w'⟩ ∧
      RawRecordEvaluationState env bounds (AssemblyLisp.collect st targetHeap next) names
        (fuel-cost) (steps+BitVec.ofNat 32 cost) pending hits s' m' dynamic ∧
      HeapPairing ⟨heap,next⟩ ⟨targetHeap,next⟩ tau ∧ SavedPairMap mark sigma tau ∧ Encodable (mapPtr tau root) ∧
      next≤ceiling.heap ∧ names.finish≤ceiling.atoms ∧
      lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' [] ∧ ScanInput w' st.world.keys := by
  have fresh:=heap_pairing_source_fresh sourcePair (raw_state_heap_fresh inputs.state)
  obtain ⟨sourceFuel,result,tau,copied,paired,rootEq,costEq,saved⟩:=
    paired_heap_collect_native_saved sourcePair cut order closed fresh source
  have capacity : result.next≤ceiling.heap := by
    rw [paired_collection_peak copied paired]
    exact peak
  obtain ⟨actions,s',m',w',run,state,rootValid,growth,effects,input⟩:=
    raw_finite_collect_simulation profile maximum inputs copied costEq encoded order capacity b address binding closure
  have frontier : next=mark+(result.next-st.data.next) := paired.nextEq
  rw [←frontier] at state paired
  rw [←rootEq] at run rootValid
  have finalBound : next≤ceiling.heap := by
    have lower:=(raw_copy_source_ticks copied).1
    omega
  exact ⟨tau,_,actions,s',m',w',run,state,paired,saved,rootValid,finalBound,inputs.atomBound,growth,effects,input⟩


/-- A current post-child fetch uses the original saved pointer encoding.
    Its freshly refetched fields use the current output map; they need not
    equal fields saved before the child. This supports Evcon current refetch. -/
theorem saved_pair_current_fetch {env : RepairedReader.EvaluatorRuntime} {bounds : ScanBounds}
    {left right : AssemblyLisp.EvalState} {names : SourceNames} {mark : Nat} {sigma tau : Nat → Nat}
    {fuel : Nat} {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {dynamic : List (Nat × List X86.Byte)}
    (paired : HeapPairing left.data right.data tau) (saved : SavedPairMap mark sigma tau)
    (included : PartialFieldLift.Included left names) (atoms : AtomFields left)
    (actual : RawRecordEvaluationState env bounds right names fuel steps pending hits s m dynamic)
    {pointer p q : Ptr} (old : OldPtr mark pointer) (found : AssemblyLisp.fetch left pointer=some (p,q)) :
    AssemblyLisp.fetch right (mapPtr sigma pointer)=some (mapPtr tau p,mapPtr tau q) := by
  have current:=paired_original_fetch paired included atoms actual found
  rwa [saved_pair_pointer saved old] at current

/-- Association lookup after a child uses the saved environment pointer and
    the current exact mapped result at the original finite cost. -/
theorem saved_pair_current_assoc {left right : Lisp.State} {mark : Nat} {sigma tau : Nat → Nat}
    (paired : HeapPairing left right tau) (saved : SavedPairMap mark sigma tau)
    {symbol cost : Nat} {environment result : Ptr} (old : OldPtr mark environment)
    (source : AssocCost left.heap (.atom symbol) environment result cost) :
    AssocCost right.heap (.atom symbol) (mapPtr sigma environment) (mapPtr tau result) cost := by
  have current:=heap_pairing_assoc paired source
  rw [saved_pair_pointer saved old] at current
  simpa only [mapPtr] using current

/-- Evlis' actual final allocation can consume the head saved under an earlier
    map and the current tail. Continuity below the tail child's saved mark
    restores complete final heap/root pairing; no old physical layout equality
    or allocation-run oracle is needed. -/
theorem saved_pair_allocation {left right : Lisp.State} {mark : Nat} {sigma tau : Nat → Nat}
    (paired : HeapPairing left right tau) (saved : SavedPairMap mark sigma tau)
    {head tail : Ptr} (oldHead : OldPtr mark head) :
    HeapPairing (Lisp.alloc left head tail)
      (Lisp.alloc right (mapPtr sigma head) (mapPtr tau tail)) tau ∧
      mapPtr tau (.cell left.next)=.cell right.next := by
  have allocated:=heap_pairing_alloc paired head tail
  rw [saved_pair_pointer saved oldHead] at allocated
  refine ⟨allocated,?_⟩
  rw [mapPtr,paired.future left.next (Nat.le_refl _),paired.nextEq]

/-- Anonymous Apply's binding derivation consumes saved parameters and
    environment under the old map, with current argument values. Both actual
    allocations per binding, exact cost/environment and full heap pairing are
    retained. No machine child run or full all18 induction is assumed. -/
theorem saved_pair_current_pairlis {left right out : Lisp.State} {mark cost : Nat}
    {sigma tau : Nat → Nat} {parameters arguments environment result : Ptr}
    (paired : HeapPairing left right tau) (saved : SavedPairMap mark sigma tau)
    (oldParameters : OldPtr mark parameters) (oldEnvironment : OldPtr mark environment)
    (source : PairlisCost left parameters arguments environment out result cost) :
    ∃ target, PairlisCost right (mapPtr sigma parameters) (mapPtr tau arguments) (mapPtr sigma environment)
      target (mapPtr tau result) cost ∧ HeapPairing out target tau := by
  obtain ⟨target,binding,finalPair⟩:=heap_pairing_pairlis source paired
  rw [saved_pair_pointer saved oldParameters,saved_pair_pointer saved oldEnvironment] at binding
  exact ⟨target,binding,finalPair⟩

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.saved_pair_map_trans
#print axioms SectorLisp.WasmBridge.RawGcBoundary.saved_pair_map_mono
#print axioms SectorLisp.WasmBridge.RawGcBoundary.saved_pair_pointer
#print axioms SectorLisp.WasmBridge.RawGcBoundary.saved_pair_cut
#print axioms SectorLisp.WasmBridge.RawGcBoundary.mixed_collection_pairing_old
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_heap_collect_native_saved
#print axioms SectorLisp.WasmBridge.RawGcBoundary.raw_paired_collect_saved
#print axioms SectorLisp.WasmBridge.RawGcBoundary.saved_pair_current_fetch
#print axioms SectorLisp.WasmBridge.RawGcBoundary.saved_pair_current_assoc

#print axioms SectorLisp.WasmBridge.RawGcBoundary.saved_pair_allocation
#print axioms SectorLisp.WasmBridge.RawGcBoundary.saved_pair_current_pairlis
