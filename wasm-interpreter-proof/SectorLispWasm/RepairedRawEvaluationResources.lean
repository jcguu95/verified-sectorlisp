import SectorLispWasm.RepairedRawEvaluationSimulation

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- A real silent prefix transports the raw-record common contract to its
recursive child; no child run or future child result is supplied. -/
theorem RawRecordEvaluationInputs.afterSilent {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {events : List X86.BiosEvent} {cost childCost fuel used : Nat} {ceiling : EvaluationCeiling}
    {names : SourceNames}
    {steps pending hits pending' hits' : I32} {s s' : StoreRecord} {m : Memory} {caller childCaller : Frame}
    {w w' : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordEvaluationInputs env bounds st events cost ceiling names fuel steps pending hits s caller m w dynamic)
    (state : RawRecordEvaluationState env bounds st names (fuel-used) (steps+BitVec.ofNat 32 used)
      pending' hits' s' m dynamic) (effects : EvaluationEffects w w' [])
    (budget : used+childCost≤cost) (instanceEq : childCaller.inst=env.inst) :
    RawRecordEvaluationInputs env bounds st events childCost ceiling names (fuel-used)
      (steps+BitVec.ofNat 32 used) pending' hits' s' childCaller m w' dynamic := by
  have enough:=inputs.enough
  have output : w'.output=w.output := by simpa using effects.output
  have eventsEq : w'.events=w.events := by simpa using effects.events
  refine ⟨state,inputs.limits,inputs.heapBound,inputs.heapSpace,inputs.atomBound,inputs.atomSpace,inputs.queueBound,
    by omega,instanceEq,?_,inputs.valid,?_,?_,?_⟩
  · exact effects.remainingInput inputs.input (by simp)
  · exact effects.mutations.trans inputs.noMutations
  · rw [output]; exact inputs.outputRoom
  · rw [eventsEq]; exact inputs.eventRoom

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationInputs.afterSilent
