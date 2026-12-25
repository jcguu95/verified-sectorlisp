import SectorLispWasm.RepairedRecordInitialized
import SectorLispWasm.RepairedRecordCertifiedMutualSimulation

namespace SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator
open Wasm SlispCompiler.Wasm

/-- Derive all initial machine/resource inputs from shipped globals, memory and
record bytes. Finite resource/host bounds remain explicit. -/
theorem record_inputs (options : Options) (maxToken : Nat) (fits : maxToken<32768) (world : X86.BiosWorld)
    (events : List X86.BiosEvent) (cost : Nat) (ceiling : EvaluationCeiling) (caller : Frame) (host : HostWorld)
    (heapSpace : ceiling.heap≤options.heapLimit) (atomBound : 478≤ceiling.atoms)
    (atomSpace : ceiling.atoms≤options.atomLimit) (queue : world.keys.length≤maxToken)
    (fuel : world.keys.length+cost≤options.fuel) (inst : caller.inst=RepairedInitialization.inst)
    (input : ScanInput host world.keys) (valid : ∀ key∈world.keys,key.scan=0 ∧ key.ascii.toNat≤127)
    (mutations : host.mutations=[])
    (output : host.output.length+(events.filterMap biosOutput).length+
      (world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144)
    (eventRoom : host.events.length+events.length+
      (world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288) :
    RecordEvaluationInputs (Profiles.evaluator options).toEvaluatorRuntime (bounds options maxToken fits)
      (recordInitialState world) events cost ceiling (initialNames world) options.fuel 0 0 0
      (BrowserWarmup.restored options) caller InitialData.memory host [] := by
  refine ⟨record_initial_state options maxToken fits world,?_,by change 0≤ceiling.heap;exact Nat.zero_le _,
    heapSpace,atomBound,atomSpace,queue,fuel,inst,input,valid,mutations,output,eventRoom⟩
  refine ⟨fits,Nat.le_refl _,options.atomBound,?_⟩
  change options.atomLimit≤cellAddress options.heapLimit
  have h:=options.atomBound; unfold cellAddress; omega

/-- All18 source-certified corrected Eval from the actual shipped initialized
state. Source certificate existence and full raw-field/failure scope remain open;
no initialized state or child machine execution is assumed. -/
theorem record_certified_eval (options : Options) (maxToken : Nat) (fits : maxToken<32768)
    (world : X86.BiosWorld) (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    {out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {after : SourceNames}
    (source : RecordCertifiedEvalCost metadata ceiling (recordInitialState world) expression environment
      out result events cost (initialNames world) after)
    (b : HostBindings) (caller : Frame) (host : HostWorld)
    (heapSpace : ceiling.heap≤options.heapLimit) (atomBound : 478≤ceiling.atoms)
    (atomSpace : ceiling.atoms≤options.atomLimit) (queue : world.keys.length≤maxToken)
    (fuel : world.keys.length+cost≤options.fuel) (inst : caller.inst=RepairedInitialization.inst)
    (input : ScanInput host world.keys) (valid : ∀ key∈world.keys,key.scan=0 ∧ key.ascii.toNat≤127)
    (mutations : host.mutations=[])
    (output : host.output.length+(events.filterMap biosOutput).length+
      (world.keys.flatMap (AssemblyReader.keyRequests browserReaderContext)).length≤262144)
    (eventRoom : host.events.length+events.length+
      (world.keys.flatMap (AssemblyReader.keyEvents browserReaderContext)).length≤524288) :
    AssemblyLisp.Eval (recordPrimitiveEffects metadata) (recordInitialState world)
      expression environment out result events ∧
    RecordEvaluationResult (Profiles.evaluator options).toEvaluatorRuntime (bounds options maxToken fits) b
      out after result events cost ceiling (evaluationCall 22 expression environment caller) options.fuel 0
      (BrowserWarmup.restored options) caller InitialData.memory host := by
  refine ⟨record_certified_eval_original source,?_⟩
  exact (record_certified_eval_simulation (Profiles.evaluator options) (bounds options maxToken fits) b metadata ceiling
    (Profiles.copyProfile options) rfl 16 (Profiles.collector_binding options).1
    (Profiles.collector_binding options).2 (Profiles.printer options) (Profiles.printer_bindings options) source)
    options.fuel 0 0 0 (BrowserWarmup.restored options) InitialData.memory caller host []
    (record_inputs options maxToken fits world events cost ceiling caller host heapSpace atomBound atomSpace queue fuel
      inst input valid mutations output eventRoom)

end SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator
#print axioms SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator.record_inputs
#print axioms SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator.record_certified_eval
