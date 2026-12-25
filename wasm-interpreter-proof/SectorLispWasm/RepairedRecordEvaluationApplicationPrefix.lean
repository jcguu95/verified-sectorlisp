import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedRecordUniformBase
import SectorLispWasm.RepairedRecordEvaluationResources
import SectorLispWasm.RepairedRecordEvaluationPrefix
import SectorLispWasm.RepairedRecordNamedSourceProperties
import SectorLispWasm.RepairedApplicationControl

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Complete application20 prefix through BOTH uniform evaluator children to the
REAL collect16 call. The pre-Evlis frontier remains saved. Source/actual I/O derives
all Apply and collector inputs. The proved collector is composed separately by
NamedEvaluationApplicationCollected; source compatibility/certificates remain explicit. -/
theorem record_evaluation_application_prefix (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (metadata : PrimitiveSourceMetadata) (before middle after : SourceNames)
    (st st1 st2 : AssemblyLisp.EvalState) (function arguments environment values result : Ptr)
    (first second : List X86.BiosEvent) (firstCost secondCost gcCost : Nat) (ceiling : EvaluationCeiling)
    (firstSource : RecordNamedEvlisCost metadata st arguments environment st1 values first firstCost before middle)
    (secondSource : RecordNamedApplyCost metadata st1 function values environment st2 result second secondCost middle after)
    (firstIH : RecordEvaluationSimulation env bounds b st st1 before middle values first firstCost ceiling
      (evaluationCall 17 arguments environment))
    (secondIH : RecordEvaluationSimulation env bounds b st1 st2 middle after result second secondCost ceiling
      (applyCall function values environment))
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : RecordEvaluationInputs env bounds st (first++second) (firstCost+secondCost+gcCost) ceiling
      before fuel steps pending hits s caller m w dynamic) :
    ∃ actions s' m' w' pending' hits' dynamic',
      BrowserRun b actions
        ⟨s,caller,[const32 (runtimeWord function),const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 20)],w⟩
        ⟨s',caller,[.local 1 (setLocalFrame (applicationValuesFrame env.inst function arguments environment st.data.next values)
          5 (.int32 (runtimeWord result))) [.label 1 []
            [const32 (BitVec.ofNat 32 st.data.next),const32 (runtimeWord result),.basic (.call 16)]]],w'⟩ ∧
      RecordEvaluationState env bounds st2 after (fuel-firstCost-secondCost)
        (steps+BitVec.ofNat 32 firstCost+BitVec.ofNat 32 secondCost) pending' hits' s' m' dynamic' ∧
      RecordEvaluationInputs env bounds st2 [] gcCost ceiling after (fuel-firstCost-secondCost)
        (steps+BitVec.ofNat 32 firstCost+BitVec.ofNat 32 secondCost) pending' hits' s'
        (setLocalFrame (applicationValuesFrame env.inst function arguments environment st.data.next values)
          5 (.int32 (runtimeWord result))) m' w' dynamic' ∧
      Encodable result ∧ lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' (first++second) := by
  let f:=applicationSavedFrame env.inst function arguments environment st.data.next
  let f4:=applicationValuesFrame env.inst function arguments environment st.data.next values
  let f5:=setLocalFrame f4 5 (.int32 (runtimeWord result))
  let rest:=toEList ([.setLocal 5]++applicationCollectCall)
  obtain ⟨_,entryRun⟩:=application_evlis_prefix env st fuel before.finish steps (BitVec.ofNat 32 st.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s m caller b w function arguments environment
    inputs.state.runtime inputs.instanceEq
  have firstState : RecordEvaluationState env bounds st before (fuel-0) (steps+BitVec.ofNat 32 0)
      pending hits s m dynamic := by simpa using inputs.state
  have firstInputs:=((inputs.tracePrefix (ceilingCost:=firstCost) (by omega)).afterSilent firstState
    (EvaluationEffects.hit w 4) (used:=0) (childCost:=firstCost) (by omega) (childCaller:=f) rfl)
  simp only [Nat.sub_zero,BitVec.add_zero] at firstInputs
  obtain ⟨_,s1,m1,w1,pending1,hits1,dynamic1,firstRun,state1,heap1,atoms1,
      encoded1,growth1,effects1,input1⟩:=firstIH fuel steps pending hits s m f (hitWorld w 4) dynamic firstInputs
  have actualFirst : EvaluationEffects w w1 first := by
    simpa only [List.nil_append] using (EvaluationEffects.hit w 4).trans effects1
  have secondParent:=inputs.afterPrefix (record_named_evlis_source_trace firstSource)
    actualFirst state1 heap1 atoms1 growth1 (used:=firstCost) (childCost:=secondCost+gcCost)
    (by omega) (childCaller:=f4) rfl
  have secondState : RecordEvaluationState env bounds st1 middle ((fuel-firstCost)-0)
      ((steps+BitVec.ofNat 32 firstCost)+BitVec.ofNat 32 0) pending1 hits1 s1 m1 dynamic1 := by
    simpa using state1
  have secondInputs:=secondParent.afterSilent secondState (EvaluationEffects.refl w1)
    (used:=0) (childCost:=secondCost) (by omega) (childCaller:=f4) rfl
  simp only [Nat.sub_zero,BitVec.add_zero] at secondInputs
  obtain ⟨_,s2,m2,w2,pending2,hits2,dynamic2,secondRun,state2,heap2,atoms2,
      encoded2,growth2,effects2,input2⟩:=
    secondIH (fuel-firstCost) (steps+BitVec.ofNat 32 firstCost) pending1 hits1 s1 m1 f4 w1 dynamic1 secondInputs
  have secondParent' : RecordEvaluationInputs env bounds st1 (second++[]) (secondCost+gcCost) ceiling middle
      (fuel-firstCost) (steps+BitVec.ofNat 32 firstCost) pending1 hits1 s1 f4 m1 w1 dynamic1 := by
    simpa only [List.append_nil] using secondParent
  have gcInputs:=secondParent'.afterPrefix (record_named_apply_source_trace secondSource)
    effects2 state2 heap2 atoms2 growth2 (used:=secondCost) (childCost:=gcCost)
    (by omega) (childCaller:=f5) rfl
  obtain ⟨_,saveValues,_⟩:=browser_run_of_reduceTrans
    (application_apply_arguments env s1 function arguments environment values st.data.next) b w1
  obtain ⟨_,saveResult,_⟩:=browser_run_of_reduceTrans
    (application_collect_arguments env s2 function arguments environment values result st.data.next) b w2
  have firstBody:=browser_run_trans (browser_run_append firstRun (toEList applicationAfterEvlis)) saveValues
  have secondBody:=browser_run_trans (browser_run_append secondRun rest) saveResult
  have body:=browser_run_trans firstBody secondBody
  have full:=browser_run_trans entryRun (browser_run_native (browser_run_label body 1 []) caller 1)
  exact ⟨_,s2,m2,w2,pending2,hits2,dynamic2,full,state2,gcInputs,encoded2,
    Nat.le_trans growth1 growth2,actualFirst.trans effects2⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.record_evaluation_application_prefix
