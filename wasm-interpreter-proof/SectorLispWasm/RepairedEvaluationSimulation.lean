import SectorLispWasm.RepairedReadSimulation
import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.EvaluationSimulation
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.PrimitiveCostConcrete
import SectorLispWasm.RepairedApplyResolveLookup
import SectorLispWasm.RepairedApplyAnonymousBinding

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Common ACTUAL state and SOURCE representation for all four evaluator calls.
Pending/frontier/ordered names are retained separately from the source EvalState.
This does not assert initialized primitive metadata coherence. -/
structure EvaluationState (env : EvaluatorRuntime) (bounds : ScanBounds)
    (st : AssemblyLisp.EvalState) (fuel finish : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (dynamic : List (Nat × List X86.Byte)) : Prop where
  runtime : EvaluatorState env st.data.next fuel finish steps (BitVec.ofNat 32 st.cache.toNat)
    pending (BitVec.ofNat 32 bounds.scratch) hits s m
  memory : EvalMemory st m
  names : ReadMemory env.toReadRuntime st.data.heap st.data.next finish dynamic m
  pages : ScanMemory bounds m
  protectedAtoms : ∀ symbol p q, st.atomicFields symbol=some (p,q) → symbol+3<finish

/-- SOURCE capacity ceilings to be certified for all finite derivation nodes.
They are independent of fuel: long computation does not by itself consume atom space. -/
abbrev EvaluationCeiling := SectorLisp.WasmBridge.EvaluationCeiling

/-- One concrete resource/host input contract. The declared heap ceiling must later
be certified to cover EVERY source intermediate heap, including Pairlis and GC.
No child execution, future machine state or primitive simulation oracle is a field. -/
structure EvaluationInputs (env : EvaluatorRuntime) (bounds : ScanBounds)
    (st : AssemblyLisp.EvalState) (events : List X86.BiosEvent) (cost : Nat) (ceiling : EvaluationCeiling)
    (fuel finish : Nat) (steps pending hits : I32) (s : StoreRecord) (caller : Frame)
    (m : Memory) (w : HostWorld) (dynamic : List (Nat × List X86.Byte)) : Prop where
  state : EvaluationState env bounds st fuel finish steps pending hits s m dynamic
  limits : ReadLimits env.toReadRuntime bounds
  heapBound : st.data.next≤ceiling.heap
  heapSpace : ceiling.heap≤env.heapLimit
  atomBound : finish≤ceiling.atoms
  atomSpace : ceiling.atoms≤env.atomLimit
  queueBound : st.world.keys.length≤bounds.maxToken
  enough : st.world.keys.length+cost≤fuel
  instanceEq : caller.inst=env.inst
  input : ScanInput w st.world.keys
  valid : ∀ key∈st.world.keys, key.scan=0 ∧ key.ascii.toNat≤127
  noMutations : w.mutations=[]
  outputRoom : w.output.length+(events.filterMap biosOutput).length+
    (st.world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144
  eventRoom : w.events.length+events.length+
    (st.world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288

/-- Full uniform result: actual caller execution, exact source result/fuel/steps,
common memory/name/atomic representation, growth and ordered I/O/remaining input.
The source heap ceiling is an explicit certificate duty, not inferred from a test. -/
def EvaluationResult (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (out : AssemblyLisp.EvalState) (result : Ptr) (events : List X86.BiosEvent) (cost : Nat) (ceiling : EvaluationCeiling)
    (code : List AdministrativeInstruction) (fuel : Nat) (steps : I32)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) : Prop :=
  ∃ actions s' m' w' finish' pending' hits' dynamic',
    BrowserRun b actions ⟨s,caller,code,w⟩ ⟨s',caller,[const32 (runtimeWord result)],w'⟩ ∧
    EvaluationState env bounds out (fuel-cost) finish' (steps+BitVec.ofNat 32 cost)
      pending' hits' s' m' dynamic' ∧ out.data.next≤ceiling.heap ∧ finish'≤ceiling.atoms ∧ Encodable result ∧
    lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' events ∧ ScanInput w' out.world.keys

/-- All child hypotheses in the shared source induction quantify over the SAME
actual-state/resource contract and return the SAME full postcondition. This definition
is not a proof that every original source constructor has this simulation. -/
def EvaluationSimulation (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st out : AssemblyLisp.EvalState) (result : Ptr) (events : List X86.BiosEvent)
    (cost : Nat) (ceiling : EvaluationCeiling) (code : Frame → List AdministrativeInstruction) : Prop :=
  ∀ (fuel finish : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte)),
    EvaluationInputs env bounds st events cost ceiling fuel finish steps pending hits s caller m w dynamic →
    EvaluationResult env bounds b out result events cost ceiling (code caller) fuel steps s caller m w

def evaluationCall (index : Nat) (expression environment : Ptr) (_caller : Frame) : List AdministrativeInstruction :=
  [const32 (runtimeWord expression),const32 (runtimeWord environment),.basic (.call index)]
def applyCall (function arguments environment : Ptr) (_caller : Frame) : List AdministrativeInstruction :=
  [const32 (runtimeWord function),const32 (runtimeWord arguments),const32 (runtimeWord environment),.basic (.call 19)]

/-- A no-I/O actual prefix derives child host resources and exact remaining input. -/
theorem EvaluationInputs.afterSilent {env : EvaluatorRuntime} {bounds : ScanBounds}
    {st : AssemblyLisp.EvalState} {events : List X86.BiosEvent} {cost childCost fuel finish used : Nat} {ceiling : EvaluationCeiling}
    {steps pending hits pending' hits' : I32} {s s' : StoreRecord} {m : Memory} {caller childCaller : Frame}
    {w w' : HostWorld} {dynamic : List (Nat × List X86.Byte)}
    (inputs : EvaluationInputs env bounds st events cost ceiling fuel finish steps pending hits s caller m w dynamic)
    (state : EvaluationState env bounds st (fuel-used) finish (steps+BitVec.ofNat 32 used)
      pending' hits' s' m dynamic) (effects : EvaluationEffects w w' [])
    (budget : used+childCost≤cost) (instanceEq : childCaller.inst=env.inst) :
    EvaluationInputs env bounds st events childCost ceiling (fuel-used) finish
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
#print axioms SectorLisp.WasmBridge.RepairedReader.EvaluationInputs.afterSilent
