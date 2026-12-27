import SectorLispWasm.RepairedRawEvaluationApplicationCollected
import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedRawCollectorInitial
import SectorLispWasm.CollectSourcePeakBudget

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- A given original car-first SOURCE collection/cost determines exact native16
fuel, root and heap. Every actual copier/move/caller run is constructed from the
SAME common evaluator input. Source child-pointer bounds and the exact peak capacity remain separate duties;
neither conservative full-tree capacity/fuel nor a future collector state is assumed. -/
theorem raw_collect_source_pointer_bounds_simulation {env : EvaluatorRuntime} {bounds : ScanBounds}
    (profile : EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    {st : AssemblyLisp.EvalState} {fuel mark gcCost next : Nat} {p root : Ptr} {out : Heap}
    {names : SourceNames} {ceiling : EvaluationCeiling} {steps pending hits : I32} {s : StoreRecord} {m : Memory}
    {caller : Frame} {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordEvaluationInputs env bounds st [] gcCost ceiling names fuel steps pending hits s caller m w dynamic)
    (source : AssemblyLisp.CarFirstHeapCollect mark st.data.heap st.data.next p out next root)
    (costSpec : HeapCollectCost mark st.data.heap st.data.next p out next root gcCost)
    (children : HeapPointerBounds st.data.heap st.data.next) (order : mark≤st.data.next) (encoded : Encodable p)
    {v : Value} (represented : Represents st.data.heap p v)
    (capacity : st.data.next+(next-mark)≤ceiling.heap)
    (b : HostBindings) (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body)) :
    ∃ actions s' m' w',
      BrowserRun b actions ⟨s,caller,[const32 (BitVec.ofNat 32 mark),const32 (runtimeWord p),.basic (.call 16)],w⟩
        ⟨s',caller,[const32 (runtimeWord root)],w'⟩ ∧
      RawRecordEvaluationState env bounds (AssemblyLisp.collect st out next) names (fuel-gcCost)
        (steps+BitVec.ofNat 32 gcCost) pending hits s' m' dynamic ∧ Encodable root ∧
      lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' [] ∧ ScanInput w' st.world.keys := by
  obtain ⟨tree,expected,treeRep,sourceCopy,heapEq,nextEq,rootEq⟩:=AssemblyLisp.car_first_heap_collect_result source
  have treeEq : tree=v := represents_unique treeRep represented
  subst tree
  have initial:=inputs.collectorInitial profile maximum order
  have validSource : CopySourceValid st.data.heap st.data.next :=
    fun index p q found => ⟨inputs.state.memory.domain index p q found,children index p q found⟩
  have valid:=AssocMemory.representedCopyPtr inputs.state.memory.toAssocMemory represented encoded
  obtain ⟨sourceLower,sourceUpper,sourceFresh⟩:=source_copy_bounds st.data.heap st.data.heap mark
    st.data.next (v.depth+1) p v expected represented initial.fresh order (by omega) sourceCopy
  have peak : st.data.next+(next-mark)=expected.next := by rw [nextEq]; omega
  have space : expected.next≤profile.runtime.limit := by
    rw [profile.limitEq]
    exact Nat.le_trans (by rwa [peak] at capacity) inputs.heapSpace
  have costTicks:=heap_collect_cost_ticks costSpec
  have budget : 1+3*(expected.next-st.data.next)≤fuel := by
    have enough:=inputs.enough
    rw [nextEq] at costTicks
    omega
  have same : caller.inst=profile.runtime.inst := inputs.instanceEq.trans profile.instanceEq.symm
  obtain ⟨r,used,s',m',w',actions,copied,run,post,usedLower,usedUpper,lower,upper,ticks,globals,growth,bytes,effects⟩:=
    collect_source_peak_budget represented validSource valid fuel steps s m initial (v.depth+1) (by omega)
      expected sourceCopy budget space b caller same w address binding closure
  have sameCopy : expected=r := Option.some.inj (sourceCopy.symm.trans copied)
  subst expected
  have sameCost : used=gcCost := by rw [nextEq] at costTicks; omega
  rw [sameCost] at post
  obtain ⟨state,rootValid⟩:=inputs.state.afterCollectorCopy profile maximum copied validSource valid order
    space post globals growth bytes
  rw [←heapEq,←nextEq] at state
  rw [←rootEq] at rootValid run
  exact ⟨actions,s',m',w',run,state,rootValid,growth,effects,effects.remainingInput inputs.input (by simp)⟩

/-- Complete actual application20, INCLUDING collect16 and original caller return,
with TWO same-contract Evlis/Apply induction hypotheses. The collector is proved
here, never a third callee IH. Original source car-first identity and capacity/
child-pointer bounds are explicit; arbitrary mixed-order integration is open. -/
theorem raw_evaluation_application_pointer_bounds (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (profile : EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (before middle after : SourceNames)
    (st st1 st2 : AssemblyLisp.EvalState) (function arguments environment values result root : Ptr)
    (out : Heap) (next : Nat) (first second : List X86.BiosEvent)
    (firstCost secondCost gcCost : Nat) (ceiling : EvaluationCeiling)
    (firstSource : SourceTraceEffects st st1 first)
    (secondSource : SourceTraceEffects st1 st2 second)
    (collected : AssemblyLisp.CarFirstHeapCollect st.data.next st2.data.heap st2.data.next result out next root)
    (gcSource : HeapCollectCost st.data.next st2.data.heap st2.data.next result out next root gcCost)
    (children : HeapPointerBounds st2.data.heap st2.data.next) (order : st.data.next≤st2.data.next)
    (v : Value) (represented : Represents st2.data.heap result v)
    (capacity : st2.data.next+(next-st.data.next)≤ceiling.heap) (heapBound : next≤ceiling.heap)
    (firstIH : RawRecordEvaluationSimulation env bounds b st st1 before middle values first firstCost ceiling
      (evaluationCall 17 arguments environment))
    (secondIH : RawRecordEvaluationSimulation env bounds b st1 st2 middle after result second secondCost ceiling
      (applyCall function values environment)) :
    RawRecordEvaluationSimulation env bounds b st (AssemblyLisp.collect st2 out next) before after root (first++second)
      (firstCost+secondCost+gcCost) ceiling (applicationCall function arguments environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  obtain ⟨prefixActs,s2,m2,w2,pending2,hits2,dynamic2,prefixRun,gcNamed,gcInputs,encoded,growth,effects12⟩:=
    raw_evaluation_application_prefix env bounds b before middle after st st1 st2
      function arguments environment values result first second firstCost secondCost gcCost ceiling
      firstSource secondSource firstIH secondIH fuel steps pending hits s m caller w dynamic inputs
  let f:=setLocalFrame (applicationValuesFrame env.inst function arguments environment st.data.next values)
    5 (.int32 (runtimeWord result))
  obtain ⟨gcActs,sFinal,mFinal,wFinal,gcRun,finalState,rootValid,growthGc,effectsGc,inputFinal⟩:=
    raw_collect_source_pointer_bounds_simulation profile maximum gcInputs collected gcSource children order encoded represented capacity
      b address binding closure
  have returned:=browser_native_return b s2 sFinal caller f f w2 wFinal gcActs
    [const32 (BitVec.ofNat 32 st.data.next),const32 (runtimeWord result),.basic (.call 16)]
    (runtimeWord root) gcRun
  have fuelEq : fuel-firstCost-secondCost-gcCost=fuel-(firstCost+secondCost+gcCost) := by omega
  have stepsEq : steps+BitVec.ofNat 32 firstCost+BitVec.ofNat 32 secondCost+BitVec.ofNat 32 gcCost=
      steps+BitVec.ofNat 32 (firstCost+secondCost+gcCost) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add,BitVec.add_assoc,←BitVec.ofNat_add]
    simp only [Nat.add_assoc]
  rw [fuelEq,stepsEq] at finalState
  have finalEffects : EvaluationEffects w wFinal (first++second) := by
    simpa only [List.append_nil] using effects12.trans effectsGc
  exact ⟨_,sFinal,mFinal,wFinal,pending2,hits2,dynamic2,browser_run_trans prefixRun returned,
    finalState,heapBound,gcInputs.atomBound,rootValid,Nat.le_trans growth growthGc,finalEffects,inputFinal⟩

/-- The COMPLETE ordinary Eval22/native21 wrapper now uses the PROVED complete
application20/collector, retaining only the TWO original Evlis/Apply IHs. Source
car-first/capacity/child-pointer certificates and global mutual discharge remain open. -/
theorem raw_evaluation_ordinary_pointer_bounds (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (profile : EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (before middle after : SourceNames)
    (st st1 st2 : AssemblyLisp.EvalState) (function arguments environment values result root : Ptr)
    (out : Heap) (next : Nat) (first second : List X86.BiosEvent)
    (firstCost secondCost gcCost : Nat) (ceiling : EvaluationCeiling)
    (firstSource : SourceTraceEffects st st1 first)
    (secondSource : SourceTraceEffects st1 st2 second)
    (collected : AssemblyLisp.CarFirstHeapCollect st.data.next st2.data.heap st2.data.next result out next root)
    (gcSource : HeapCollectCost st.data.next st2.data.heap st2.data.next result out next root gcCost)
    (children : HeapPointerBounds st2.data.heap st2.data.next) (order : st.data.next≤st2.data.next)
    (v : Value) (represented : Represents st2.data.heap result v)
    (capacity : st2.data.next+(next-st.data.next)≤ceiling.heap) (heapBound : next≤ceiling.heap)
    (firstIH : RawRecordEvaluationSimulation env bounds b st st1 before middle values first firstCost ceiling
      (evaluationCall 17 arguments environment))
    (secondIH : RawRecordEvaluationSimulation env bounds b st1 st2 middle after result second secondCost ceiling
      (applyCall function values environment))
    (index : Nat) (node : AssemblyLisp.fetch st (.cell index)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18) :
    RawRecordEvaluationSimulation env bounds b st (AssemblyLisp.collect st2 out next) before after root (first++second)
      (1+(firstCost+secondCost+gcCost)) ceiling (evaluationCall 22 (.cell index) environment) := by
  exact raw_evaluation_ordinary_wrapper env bounds b before after st (AssemblyLisp.collect st2 out next) index
    function arguments environment root (first++second) (firstCost+secondCost+gcCost) ceiling node notQuote notCond
    (raw_evaluation_application_pointer_bounds env bounds b profile maximum address binding closure before middle after st st1 st2 function arguments environment values result root out next first second
      firstCost secondCost gcCost ceiling firstSource secondSource collected gcSource children order v represented
      capacity heapBound firstIH secondIH)

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_collect_source_pointer_bounds_simulation
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_evaluation_application_pointer_bounds
#print axioms SectorLisp.WasmBridge.RepairedReader.raw_evaluation_ordinary_pointer_bounds
