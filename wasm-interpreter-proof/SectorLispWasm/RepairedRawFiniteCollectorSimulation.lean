import SectorLispWasm.RepairedRawCollectorEncoding

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Finite executable source copy derives all post-collection field/root
    encodings from the initial actual raw memory. Unvisited dangling fields and
    opaque old roots need no liveness or represented-tree premise. -/
theorem RawRecordEvaluationState.afterFiniteCollector {env : EvaluatorRuntime} {bounds : ScanBounds}
    (profile : EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {st : AssemblyLisp.EvalState} {names : SourceNames} {fuel used mark sourceFuel : Nat}
    {pointer : Ptr} {result : CopyResult} {steps pending hits : I32}
    {s s' : StoreRecord} {m m' : Memory} {dynamic : List (Nat × List X86.Byte)}
    (initial : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic)
    (source : copy st.data.heap mark sourceFuel st.data.heap st.data.next pointer=some result)
    (encoded : Encodable pointer) (order : mark≤st.data.next) (space : result.next≤profile.runtime.limit)
    (post : CollectedState profile.runtime (C.compactHeap result.heap mark st.data.next (result.next-st.data.next))
      (mark+(result.next-st.data.next)) (fuel-used) (steps+BitVec.ofNat 32 used) s' m')
    (globals : PairlisStoreFrame s s') (growth : lengthMem m≤lengthMem m')
    (bytes : ScanPreserves m m' 65536) :
    RawRecordEvaluationState env bounds
      (AssemblyLisp.collect st (C.compactHeap result.heap mark st.data.next (result.next-st.data.next))
        (mark+(result.next-st.data.next))) names (fuel-used) (steps+BitVec.ofNat 32 used)
      pending hits s' m' dynamic ∧ Encodable (mapPtr (C.renumber mark st.data.next) result.root) := by
  have words : 32768+4*result.next≤4294967296 := by
    have limit:=profile.runtime.addressBound
    unfold cellAddress at limit
    omega
  have fields:=initial.memory.toAssocMemory.children
  obtain ⟨copiedFields,copiedRoot⟩:=raw_logical_gc_encodings (copy_logical_car_first source)
    fields fields encoded words
  exact ⟨initial.afterCollector profile maximum post (raw_compact_heap_encodings order copiedFields)
    globals growth bytes,raw_renumber_encoded order copiedRoot⟩

/-- Construct complete actual native16 and the full raw evaluator post-state
    from finite executable SOURCE copy. Exact peak/fuel duties remain explicit;
    neither future machine memory, global child liveness, source heap ordering
    nor a represented tree is assumed. -/
theorem raw_finite_collect_simulation {env : EvaluatorRuntime} {bounds : ScanBounds}
    (profile : EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {st : AssemblyLisp.EvalState} {names : SourceNames} {ceiling : EvaluationCeiling}
    {fuel cost mark sourceFuel : Nat} {pointer : Ptr} {result : CopyResult}
    {steps pending hits : I32} {s : StoreRecord} {m : Memory} {caller : Frame}
    {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordEvaluationInputs env bounds st [] cost ceiling names fuel steps pending hits s caller m w dynamic)
    (source : copy st.data.heap mark sourceFuel st.data.heap st.data.next pointer=some result)
    (costEq : cost=1+3*(result.next-st.data.next)) (encoded : Encodable pointer)
    (order : mark≤st.data.next) (capacity : result.next≤ceiling.heap)
    (b : HostBindings) (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    ∃ actions s' m' w',
      BrowserRun b actions ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord pointer),.basic (.call 16)],w⟩
        ⟨s',caller,[const32 (runtimeWord (mapPtr (C.renumber mark st.data.next) result.root))],w'⟩ ∧
      RawRecordEvaluationState env bounds
        (AssemblyLisp.collect st (C.compactHeap result.heap mark st.data.next (result.next-st.data.next))
          (mark+(result.next-st.data.next))) names (fuel-cost) (steps+BitVec.ofNat 32 cost)
        pending hits s' m' dynamic ∧ Encodable (mapPtr (C.renumber mark st.data.next) result.root) ∧
      lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' [] ∧ ScanInput w' st.world.keys := by
  have initial:=inputs.collectorInitial profile maximum order
  have fields : ∀ index p q, st.data.heap index=some (p,q) →
      index<st.data.next ∧ Encodable p ∧ Encodable q :=
    fun index p q found => ⟨inputs.state.memory.domain index p q found,
      inputs.state.memory.toAssocMemory.children index p q found⟩
  have budget : 1+3*(result.next-st.data.next)≤fuel := by have enough:=inputs.enough;omega
  have space : result.next≤profile.runtime.limit := by
    rw [profile.limitEq]
    exact Nat.le_trans capacity inputs.heapSpace
  have same : caller.inst=profile.runtime.inst := inputs.instanceEq.trans profile.instanceEq.symm
  obtain ⟨r,used,s',m',w',actions,copied,run,post,positive,lower,ticks,globals,growth,bytes,effects⟩:=
    raw_collect_source_correct fields encoded fuel steps s m initial sourceFuel result source budget space
      b caller same w address binding closure
  have sameResult : result=r := Option.some.inj (source.symm.trans copied)
  subst r
  have sameCost : used=cost := by omega
  rw [sameCost] at post
  obtain ⟨state,root⟩:=inputs.state.afterFiniteCollector profile maximum source encoded order space post globals growth bytes
  exact ⟨actions,s',m',w',run,state,root,growth,effects,effects.remainingInput inputs.input (by simp)⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationState.afterFiniteCollector
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_finite_collect_simulation
