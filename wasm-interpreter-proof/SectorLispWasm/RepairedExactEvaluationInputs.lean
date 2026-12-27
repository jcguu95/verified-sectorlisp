import SectorLispWasm.RepairedPairedEvaluationSimulation

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- The SAME raw/host/state capacities, with the exact finite tick budget.
Unconsumed input is not charged as extra fuel. No execution is a field; READ's
precise finite-source construction remains a separate proof obligation. -/
structure RawRecordExactEvaluationInputs (env : EvaluatorRuntime) (bounds : ScanBounds)
    (st : AssemblyLisp.EvalState) (events : List X86.BiosEvent) (cost : Nat) (ceiling : EvaluationCeiling)
    (names : SourceNames) (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (caller : Frame)
    (m : Memory) (w : HostWorld) (dynamic : List (Nat × List X86.Byte)) : Prop where
  state : RawRecordEvaluationState env bounds st names fuel steps pending hits s m dynamic
  limits : ReadLimits env.toReadRuntime bounds
  heapBound : st.data.next≤ceiling.heap
  heapSpace : ceiling.heap≤env.heapLimit
  atomBound : names.finish≤ceiling.atoms
  atomSpace : ceiling.atoms≤env.atomLimit
  queueBound : st.world.keys.length≤bounds.maxToken
  enough : cost≤fuel
  instanceEq : caller.inst=env.inst
  input : ScanInput w st.world.keys
  valid : ∀ key∈st.world.keys, key.scan=0 ∧ key.ascii.toNat≤127
  noMutations : w.mutations=[]
  outputRoom : w.output.length+(events.filterMap biosOutput).length+
    (st.world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144
  eventRoom : w.events.length+events.length+
    (st.world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288


/-- The existing conservative successful contract implies the precise input
contract; no older execution or source scope is changed. -/
theorem RawRecordEvaluationInputs.exact {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {events : List X86.BiosEvent} {cost fuel : Nat} {ceiling : EvaluationCeiling}
    {names : SourceNames} {steps pending hits : I32} {s : StoreRecord} {caller : Frame}
    {m : Memory} {w : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordEvaluationInputs env bounds st events cost ceiling names fuel steps pending hits s caller m w dynamic) :
    RawRecordExactEvaluationInputs env bounds st events cost ceiling names fuel steps pending hits s caller m w dynamic := by
  have enough:=inputs.enough
  exact ⟨inputs.state,inputs.limits,inputs.heapBound,inputs.heapSpace,inputs.atomBound,inputs.atomSpace,
    inputs.queueBound,by omega,inputs.instanceEq,inputs.input,inputs.valid,inputs.noMutations,inputs.outputRoom,inputs.eventRoom⟩

/-- A real silent prefix transports the raw-record common contract to its
recursive child; no child run or future child result is supplied. -/
theorem RawRecordExactEvaluationInputs.afterSilent {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {events : List X86.BiosEvent} {cost childCost fuel used : Nat} {ceiling : EvaluationCeiling}
    {names : SourceNames}
    {steps pending hits pending' hits' : I32} {s s' : StoreRecord} {m : Memory} {caller childCaller : Frame}
    {w w' : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : RawRecordExactEvaluationInputs env bounds st events cost ceiling names fuel steps pending hits s caller m w dynamic)
    (state : RawRecordEvaluationState env bounds st names (fuel-used) (steps+BitVec.ofNat 32 used)
      pending' hits' s' m dynamic) (effects : EvaluationEffects w w' [])
    (budget : used+childCost≤cost) (instanceEq : childCaller.inst=env.inst) :
    RawRecordExactEvaluationInputs env bounds st events childCost ceiling names (fuel-used)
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
namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- The same full paired child result under exact-cost inputs. This stronger
contract is established here for actual pure branches; full all18 construction,
including precise READ and PRINT matching, is not asserted. -/
def PairedPreciseEvaluationSimulation (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (source out : AssemblyLisp.EvalState) (before after : SourceNames) (result : Ptr)
    (events : List X86.BiosEvent) (cost : Nat) (ceiling : EvaluationCeiling)
    (code : (Nat → Nat) → Frame → List AdministrativeInstruction) : Prop :=
  ∀ (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat)
    (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (w : HostWorld) (dynamic : List (Nat × List X86.Byte)),
    PairedEvaluationState source actual sigma before →
    RawRecordExactEvaluationInputs env bounds actual events cost ceiling before fuel steps pending hits s caller m w dynamic →
    PairedEvaluationResult env bounds b source out sigma after result events cost ceiling
      (code sigma caller) fuel steps s caller m w

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordEvaluationInputs.exact
#print axioms SectorLisp.WasmBridge.RepairedReader.RawRecordExactEvaluationInputs.afterSilent
