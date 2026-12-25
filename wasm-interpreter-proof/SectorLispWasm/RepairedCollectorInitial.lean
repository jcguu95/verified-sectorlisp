import SectorLispWasm.RepairedCollectorEvaluatorState
import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.CollectorPointers
import SectorLispWasm.RepairedEvaluationSimulation

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Successful represented cells cannot exist above the current source frontier. -/
theorem AssocMemory.fresh {heap : Heap} {count : Nat} {m : Memory}
    (memory : AssocMemory heap count m) : FreshFrom heap count := by
  intro index above
  cases found : heap index with
  | none => rfl
  | some pair =>
    rcases pair with ⟨p,q⟩
    have below:=memory.domain index p q found
    omega

/-- Original source allocation ordering plus the CURRENT represented heap
supplies all copier source child tags/domain, without assuming them separately. -/
theorem AssocMemory.copySourceValid {heap : Heap} {count : Nat} {m : Memory}
    (memory : AssocMemory heap count m) (ordered : HeapOrdered heap) : CopySourceValid heap count := by
  intro index p q found
  have below:=memory.domain index p q found
  obtain ⟨oldp,oldq⟩:=ordered index p q found
  obtain ⟨encp,encq⟩:=memory.children index p q found
  refine ⟨below,?_,?_⟩
  · cases p with
    | atom atom => exact encp
    | cell child => change child<count; change child<index at oldp; omega
  · cases q with
    | atom atom => exact encq
    | cell child => change child<count; change child<index at oldq; omega

/-- A represented result has a live source cell or an already valid atom tag. -/
theorem AssocMemory.representedCopyPtr {heap : Heap} {count : Nat} {m : Memory} {p : Ptr} {v : Value}
    (memory : AssocMemory heap count m) (represented : Represents heap p v) (encoded : Encodable p) :
    CopyPtrValid count p := by
  cases represented with
  | atom atom => exact encoded
  | @cons index p q x y found left right => exact memory.domain index p q found

/-- The CURRENT common evaluator input supplies every initial copier state field:
physical pages, globals, original stored source, freshness, ordering and capacity.
Only exact runtime data correspondence and the saved source mark are parameters. -/
theorem EvaluationInputs.collectorInitial {env : EvaluatorRuntime} {bounds : ScanBounds}
    (profile : EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {st : AssemblyLisp.EvalState} {events : List X86.BiosEvent} {cost fuel finish mark : Nat}
    {ceiling : EvaluationCeiling} {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {caller : Frame} {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : EvaluationInputs env bounds st events cost ceiling fuel finish steps pending hits s caller m w dynamic)
    (order : mark≤st.data.next) :
    CopyRuntimeState profile.runtime st.data.heap st.data.heap mark st.data.next st.data.next fuel steps s m := by
  have limit : st.data.next≤profile.runtime.limit := by
    rw [profile.limitEq]; exact Nat.le_trans inputs.heapBound inputs.heapSpace
  refine ⟨?_,?_,?_,?_,?_,inputs.state.runtime.fuelFits,limit,inputs.state.runtime.memory,
    inputs.state.pages.address,?_,?_,?_,staging_heap_initial _ _ _ _ _ inputs.state.memory.stored,
    AssocMemory.fresh inputs.state.memory.toAssocMemory,order,Nat.le_refl _⟩
  · rw [profile.funcsEq]; exact inputs.state.runtime.funcs
  · simpa only [profile.countEq] using inputs.state.runtime.countLookup
  · simpa only [profile.fuelEq] using inputs.state.runtime.fuelLookup
  · simpa only [profile.stepsEq] using inputs.state.runtime.stepsLookup
  · simpa only [profile.limitGlobalEq] using inputs.state.runtime.heapLimitLookup
  · simpa only [maximum] using inputs.state.pages.pages
  · simpa only [maximum] using inputs.state.pages.maximum
  · exact EvalMemory.heap_frontier inputs.state.memory

/-- SOURCE copy pointer bounds and the ACTUAL post-state restore the complete
common EvaluationState, including encoded cells, atomic loads, ordered names,
globals, pages and protected atoms. No full successor memory/state is an input. -/
theorem EvaluationState.afterCollectorCopy {env : EvaluatorRuntime} {bounds : ScanBounds}
    (profile : EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {st : AssemblyLisp.EvalState} {fuel finish mark sourceFuel used : Nat} {p : Ptr} {r : CopyResult}
    {steps pending hits : I32} {s s' : StoreRecord} {m m' : Memory} {dynamic : List (Nat × List X86.Byte)}
    (initial : EvaluationState env bounds st fuel finish steps pending hits s m dynamic)
    (source : copy st.data.heap mark sourceFuel st.data.heap st.data.next p=some r)
    (validSource : CopySourceValid st.data.heap st.data.next) (valid : CopyPtrValid st.data.next p)
    (order : mark≤st.data.next) (space : r.next≤profile.runtime.limit)
    (post : CollectedState profile.runtime (C.compactHeap r.heap mark st.data.next (r.next-st.data.next))
      (mark+(r.next-st.data.next)) (fuel-used) (steps+BitVec.ofNat 32 used) s' m')
    (globals : PairlisStoreFrame s s') (growth : lengthMem m≤lengthMem m')
    (bytes : ScanPreserves m m' 65536) :
    EvaluationState env bounds
      (AssemblyLisp.collect st (C.compactHeap r.heap mark st.data.next (r.next-st.data.next)) (mark+(r.next-st.data.next)))
      (fuel-used) finish (steps+BitVec.ofNat 32 used) pending hits s' m' dynamic ∧
    Encodable (mapPtr (C.renumber mark st.data.next) r.root) := by
  have initialChildren : HeapPointerBounds st.data.heap st.data.next :=
    fun index u v found => (validSource index u v found).2
  obtain ⟨_,children,rootValid⟩:=logical_gc_pointer_bounds (copy_logical_car_first source)
    validSource order (Nat.le_refl _) initialChildren valid
  have represented:=post.toAssocMemory (compact_heap_encoded children order space)
  have atomMap : (AssemblyLisp.collect st (C.compactHeap r.heap mark st.data.next (r.next-st.data.next))
      (mark+(r.next-st.data.next))).atomicFields=st.atomicFields := rfl
  refine ⟨⟨initial.runtime.afterCollector profile post globals,
    initial.memory.afterCollector represented atomMap bytes growth,?_,ScanMemory.afterCollector post maximum,initial.protectedAtoms⟩,
    renamed_pointer_encoded order rootValid space⟩
  exact initial.names.afterCollector bytes growth post.stored post.covers (by have finishBound:=initial.runtime.finishBound; omega)

/-- COMPLETE actual native16, entered from the common input contract, returns
FULL EvaluationState and an encoded root. Capacity is a SOURCE copied-tree bound;
this constructs one car-first original result, not arbitrary mixed-order identity. -/
theorem collect_evaluation_state {env : EvaluatorRuntime} {bounds : ScanBounds}
    (profile : EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {st : AssemblyLisp.EvalState} {events : List X86.BiosEvent} {cost fuel finish mark : Nat}
    {ceiling : EvaluationCeiling} {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {caller : Frame} {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : EvaluationInputs env bounds st events cost ceiling fuel finish steps pending hits s caller m w dynamic)
    {p : Ptr} {v : Value} (represented : Represents st.data.heap p v)
    (validSource : CopySourceValid st.data.heap st.data.next) (valid : CopyPtrValid st.data.next p)
    (order : mark≤st.data.next) (budget : 3*v.cells+1≤fuel)
    (capacity : st.data.next+v.cells≤ceiling.heap)
    (b : HostBindings) (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    ∃ out next root used s' m' w' actions,
      AssemblyLisp.CarFirstHeapCollect mark st.data.heap st.data.next p out next root ∧
      HeapCollectCost mark st.data.heap st.data.next p out next root used ∧
      BrowserRun b actions ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord p),.basic (.call 16)],w⟩
        ⟨s',caller,[const32 (runtimeWord root)],w'⟩ ∧
      EvaluationState env bounds (AssemblyLisp.collect st out next) (fuel-used) finish
        (steps+BitVec.ofNat 32 used) pending hits s' m' dynamic ∧ Encodable root ∧
      next≤mark+v.cells ∧ used=1+3*(next-mark) ∧ lengthMem m≤lengthMem m' ∧
      EvaluationEffects w w' [] ∧ ScanInput w' st.world.keys := by
  have initial:=inputs.collectorInitial profile maximum order
  have space : st.data.next+v.cells≤profile.runtime.limit := by
    rw [profile.limitEq]; exact Nat.le_trans capacity inputs.heapSpace
  have same : caller.inst=profile.runtime.inst := inputs.instanceEq.trans profile.instanceEq.symm
  obtain ⟨r,used,s',m',w',actions,copied,run,post,usedLower,usedUpper,lower,upper,ticks,globals,growth,bytes,effects⟩:=
    collect_exact_ticks represented validSource valid fuel steps s m initial (v.depth+1) (by omega)
      budget space b caller same w address binding closure
  obtain ⟨state,root⟩:=inputs.state.afterCollectorCopy profile maximum copied validSource valid order
    (Nat.le_trans upper space) post globals growth bytes
  have source : AssemblyLisp.CarFirstHeapCollect mark st.data.heap st.data.next p
      (C.compactHeap r.heap mark st.data.next (r.next-st.data.next)) (mark+(r.next-st.data.next))
      (mapPtr (C.renumber mark st.data.next) r.root) := .run represented copied
  obtain ⟨sourceCost,costSpec⟩:=heap_collect_cost_exists (AssemblyLisp.car_first_heap_collect_erases source)
  have costTicks:=heap_collect_cost_ticks costSpec
  have costEq : sourceCost=used := by omega
  subst sourceCost
  exact ⟨_,_,_,used,s',m',w',actions,source,costSpec,run,state,root,by omega,by omega,growth,effects,
    effects.remainingInput inputs.input (by simp)⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.AssocMemory.fresh
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluationInputs.collectorInitial
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluationState.afterCollectorCopy
#print axioms SectorLisp.WasmBridge.RepairedReader.collect_evaluation_state

#print axioms SectorLisp.WasmBridge.RepairedReader.AssocMemory.copySourceValid
#print axioms SectorLisp.WasmBridge.RepairedReader.AssocMemory.representedCopyPtr
