import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedRecordEvaluationOrdinary
import SectorLispWasm.RepairedRecordEvaluationApplicationPrefix
import SectorLispWasm.RepairedRecordCollectorPeakSimulation
import SectorLispWasm.RepairedEvaluationOrdinary

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Complete actual application20, INCLUDING collect16 and original caller return,
with TWO same-contract Evlis/Apply induction hypotheses. The collector is proved
here, never a third callee IH. Original source car-first identity and capacity/
ordering certificates are explicit; arbitrary mixed-order integration is open. -/
theorem record_evaluation_application_collected (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (profile : EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (metadata : PrimitiveSourceMetadata) (before middle after : SourceNames)
    (st st1 st2 : AssemblyLisp.EvalState) (function arguments environment values result root : Ptr)
    (out : Heap) (next : Nat) (first second : List X86.BiosEvent)
    (firstCost secondCost gcCost : Nat) (ceiling : EvaluationCeiling)
    (firstSource : RecordNamedEvlisCost metadata st arguments environment st1 values first firstCost before middle)
    (secondSource : RecordNamedApplyCost metadata st1 function values environment st2 result second secondCost middle after)
    (collected : AssemblyLisp.CarFirstHeapCollect st.data.next st2.data.heap st2.data.next result out next root)
    (gcSource : HeapCollectCost st.data.next st2.data.heap st2.data.next result out next root gcCost)
    (ordered : HeapOrdered st2.data.heap) (order : st.data.next≤st2.data.next)
    (v : Value) (represented : Represents st2.data.heap result v)
    (capacity : st2.data.next+(next-st.data.next)≤ceiling.heap) (heapBound : next≤ceiling.heap)
    (firstIH : RecordEvaluationSimulation env bounds b st st1 before middle values first firstCost ceiling
      (evaluationCall 17 arguments environment))
    (secondIH : RecordEvaluationSimulation env bounds b st1 st2 middle after result second secondCost ceiling
      (applyCall function values environment)) :
    RecordEvaluationSimulation env bounds b st (AssemblyLisp.collect st2 out next) before after root (first++second)
      (firstCost+secondCost+gcCost) ceiling (applicationCall function arguments environment) := by
  intro fuel steps pending hits s m caller w dynamic inputs
  obtain ⟨prefixActs,s2,m2,w2,pending2,hits2,dynamic2,prefixRun,gcNamed,gcInputs,encoded,growth,effects12⟩:=
    record_evaluation_application_prefix env bounds b metadata before middle after st st1 st2
      function arguments environment values result first second firstCost secondCost gcCost ceiling
      firstSource secondSource firstIH secondIH fuel steps pending hits s m caller w dynamic inputs
  let f:=setLocalFrame (applicationValuesFrame env.inst function arguments environment st.data.next values)
    5 (.int32 (runtimeWord result))
  obtain ⟨gcActs,sFinal,mFinal,wFinal,gcRun,finalState,rootValid,growthGc,effectsGc,inputFinal⟩:=
    record_collect_source_peak_simulation profile maximum gcInputs collected gcSource ordered order encoded represented capacity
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
car-first/capacity/ordering certificates and global mutual discharge remain open. -/
theorem record_evaluation_ordinary_collected (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (profile : EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (metadata : PrimitiveSourceMetadata) (before middle after : SourceNames)
    (st st1 st2 : AssemblyLisp.EvalState) (function arguments environment values result root : Ptr)
    (out : Heap) (next : Nat) (first second : List X86.BiosEvent)
    (firstCost secondCost gcCost : Nat) (ceiling : EvaluationCeiling)
    (firstSource : RecordNamedEvlisCost metadata st arguments environment st1 values first firstCost before middle)
    (secondSource : RecordNamedApplyCost metadata st1 function values environment st2 result second secondCost middle after)
    (collected : AssemblyLisp.CarFirstHeapCollect st.data.next st2.data.heap st2.data.next result out next root)
    (gcSource : HeapCollectCost st.data.next st2.data.heap st2.data.next result out next root gcCost)
    (ordered : HeapOrdered st2.data.heap) (order : st.data.next≤st2.data.next)
    (v : Value) (represented : Represents st2.data.heap result v)
    (capacity : st2.data.next+(next-st.data.next)≤ceiling.heap) (heapBound : next≤ceiling.heap)
    (firstIH : RecordEvaluationSimulation env bounds b st st1 before middle values first firstCost ceiling
      (evaluationCall 17 arguments environment))
    (secondIH : RecordEvaluationSimulation env bounds b st1 st2 middle after result second secondCost ceiling
      (applyCall function values environment))
    (index : Nat) (node : AssemblyLisp.fetch st (.cell index)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18) :
    RecordEvaluationSimulation env bounds b st (AssemblyLisp.collect st2 out next) before after root (first++second)
      (1+(firstCost+secondCost+gcCost)) ceiling (evaluationCall 22 (.cell index) environment) := by
  exact record_evaluation_ordinary_wrapper env bounds b before after st (AssemblyLisp.collect st2 out next) index
    function arguments environment root (first++second) (firstCost+secondCost+gcCost) ceiling node notQuote notCond
    (record_evaluation_application_collected env bounds b profile maximum address binding closure metadata before middle after st st1 st2 function arguments environment values result root out next first second
      firstCost secondCost gcCost ceiling firstSource secondSource collected gcSource ordered order v represented
      capacity heapBound firstIH secondIH)

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.record_evaluation_application_collected

#print axioms SectorLisp.WasmBridge.RepairedReader.record_evaluation_ordinary_collected
