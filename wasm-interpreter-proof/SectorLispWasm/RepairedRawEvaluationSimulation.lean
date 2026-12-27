import SectorLispWasm.RepairedRawEvaluationState
import SectorLispWasm.RepairedEvaluationSimulation

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/-- Common recursive contract using actual decoder-admitted raw fields, including
states after READ. Per-node resource certificates remain a separate duty. -/
structure RawRecordEvaluationInputs (env : EvaluatorRuntime) (bounds : ScanBounds)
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
def RawRecordEvaluationResult (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (out : AssemblyLisp.EvalState) (names : SourceNames) (result : Ptr) (events : List X86.BiosEvent) (cost : Nat) (ceiling : EvaluationCeiling)
    (code : List AdministrativeInstruction) (fuel : Nat) (steps : I32)
    (s : StoreRecord) (caller : Frame) (m : Memory) (w : HostWorld) : Prop :=
  ∃ actions s' m' w' pending' hits' dynamic',
    BrowserRun b actions ⟨s,caller,code,w⟩ ⟨s',caller,[const32 (runtimeWord result)],w'⟩ ∧
    RawRecordEvaluationState env bounds out names (fuel-cost) (steps+BitVec.ofNat 32 cost)
      pending' hits' s' m' dynamic' ∧ out.data.next≤ceiling.heap ∧ names.finish≤ceiling.atoms ∧ Encodable result ∧
    lengthMem m≤lengthMem m' ∧ EvaluationEffects w w' events ∧ ScanInput w' out.world.keys

/-- All child hypotheses in the shared source induction quantify over the SAME
actual-state/resource contract and return the SAME full postcondition. This definition
is not a proof that every original source constructor has this simulation. -/
def RawRecordEvaluationSimulation (env : EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (st out : AssemblyLisp.EvalState) (before after : SourceNames) (result : Ptr) (events : List X86.BiosEvent)
    (cost : Nat) (ceiling : EvaluationCeiling) (code : Frame → List AdministrativeInstruction) : Prop :=
  ∀ (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory)
    (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte)),
    RawRecordEvaluationInputs env bounds st events cost ceiling before fuel steps pending hits s caller m w dynamic →
    RawRecordEvaluationResult env bounds b out after result events cost ceiling (code caller) fuel steps s caller m w

end SectorLisp.WasmBridge.RepairedReader
