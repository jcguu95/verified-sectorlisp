import SectorLispWasm.RepairedRawEvaluationPrefix
import SectorLispWasm.RepairedExactEvaluationInputs
import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedRawEvaluationSimulation

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Restrict the remaining source trace without changing actual initial state.
The parent source-event capacity supplies either smaller child trace. -/
theorem RawRecordExactEvaluationInputs.tracePrefix {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {first second : List X86.BiosEvent} {cost ceilingCost fuel : Nat}
    {names : SourceNames} {ceiling : EvaluationCeiling} {steps pending hits : I32} {s : StoreRecord} {caller : Frame}
    {m : Memory} {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordExactEvaluationInputs env bounds st (first++second) cost ceiling names fuel steps pending hits s caller m w dynamic)
    (budget : ceilingCost≤cost) :
    RawRecordExactEvaluationInputs env bounds st first ceilingCost ceiling names fuel steps pending hits s caller m w dynamic := by
  have enough:=inputs.enough
  have outRoom:=inputs.outputRoom
  have eventRoom:=inputs.eventRoom
  simp only [List.filterMap_append,List.length_append] at outRoom eventRoom
  exact ⟨inputs.state,inputs.limits,inputs.heapBound,inputs.heapSpace,inputs.atomBound,inputs.atomSpace,
    inputs.queueBound,by omega,inputs.instanceEq,inputs.input,inputs.valid,
    inputs.noMutations,by omega,by omega⟩

/-- Source keyboard-prefix effects and ACTUAL I/O derive every child's host/fuel,
queue, memory and source-capacity resource from a completed prefix. No future
execution is assumed; the common post-state supplied by the IH is reused directly. -/
theorem RawRecordExactEvaluationInputs.afterPrefix {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st middle : AssemblyLisp.EvalState} {first second : List X86.BiosEvent}
    {cost childCost fuel used : Nat} {ceiling : EvaluationCeiling}
    {names names' : SourceNames} {steps pending hits pending' hits' : I32} {s s' : StoreRecord} {caller childCaller : Frame}
    {m m' : Memory} {w w' : HostWorld} {dynamic dynamic' : List (Nat × List X86.Byte)}
    (inputs : RawRecordExactEvaluationInputs env bounds st (first++second) cost ceiling names fuel steps pending hits s caller m w dynamic)
    (source : SourceTraceEffects st middle first) (effects : EvaluationEffects w w' first)
    (state : RawRecordEvaluationState env bounds middle names' (fuel-used) (steps+BitVec.ofNat 32 used)
      pending' hits' s' m' dynamic')
    (heapBound : middle.data.next≤ceiling.heap) (atomBound : names'.finish≤ceiling.atoms)
    (_growth : lengthMem m≤lengthMem m') (budget : used+childCost≤cost)
    (instanceEq : childCaller.inst=env.inst) :
    RawRecordExactEvaluationInputs env bounds middle second childCost ceiling names' (fuel-used)
      (steps+BitVec.ofNat 32 used) pending' hits' s' childCaller m' w' dynamic' := by
  have queue : middle.world.keys.length≤st.world.keys.length := by
    have lengths:=congrArg List.length source.keys
    simp only [List.length_append] at lengths
    omega
  have enough:=inputs.enough
  refine ⟨state,inputs.limits,heapBound,inputs.heapSpace,atomBound,inputs.atomSpace,
    Nat.le_trans queue inputs.queueBound,by omega,instanceEq,
    effects.remainingInput inputs.input source.keys.symm,?_,effects.mutations.trans inputs.noMutations,?_,?_⟩
  · intro key member
    apply inputs.valid key
    rw [←source.keys]
    exact List.mem_append_right _ member
  · have room:=inputs.outputRoom
    have prefixLength:=effects.output_length
    rw [←source.keys,List.flatMap_append,List.filterMap_append,List.length_append,List.length_append] at room
    omega
  · have room:=inputs.eventRoom
    have prefixLength:=effects.event_length
    rw [←source.keys,List.flatMap_append,List.length_append,List.length_append] at room
    omega

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordExactEvaluationInputs.tracePrefix
#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordExactEvaluationInputs.afterPrefix
