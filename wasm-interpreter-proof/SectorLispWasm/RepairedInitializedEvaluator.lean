import SectorLispWasm.RepairedEvaluatorProfiles
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator
open Wasm SlispCompiler.Wasm
abbrev Options := SectorLisp.WasmBridge.BrowserWarmup.Options

/-- One shared reader/copier page budget from the actual declared memory maximum. -/
def bounds (options : Options) (maxToken : Nat) (fits : maxToken<32768) : ScanBounds := {
  scratch := cellAddress options.heapLimit
  maxToken := maxToken
  maxPages := 2048
  addressBound := by have h:=options.heapBound; unfold cellAddress; omega
  pageBound := by have h:=options.heapBound; unfold ceilingPages cellAddress; omega
  pagesFit := by decide
}

def initialNames (world : X86.BiosWorld) : SourceNames := .ofReader (InitialSource.reader world)

theorem state (options : Options) (maxToken : Nat) (fits : maxToken<32768) (world : X86.BiosWorld) :
    EvaluationState (Profiles.evaluator options).toEvaluatorRuntime (bounds options maxToken fits)
      (InitialSource.state world) options.fuel 478 0 0 0
      (BrowserWarmup.restored options) InitialData.memory [] := by
  refine ⟨Profiles.evaluator_state options,InitialSource.eval_memory world,initial_memory options,?_,
    InitialSource.reader_atomic_below world⟩
  refine ⟨by rfl,⟨1,?_,by change 1≤2048; decide⟩,by change decide ((2048:Nat)≤2048)=true; rfl⟩
  rw [InitialData.memory_length]; rfl

theorem inputs (options : Options) (maxToken : Nat) (fits : maxToken<32768) (world : X86.BiosWorld)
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
    EvaluationInputs (Profiles.evaluator options).toEvaluatorRuntime (bounds options maxToken fits)
      (InitialSource.state world) events cost ceiling options.fuel 478 0 0 0
      (BrowserWarmup.restored options) caller InitialData.memory host [] := by
  refine ⟨state options maxToken fits world,?_,by simp only [InitialSource.state]; omega,
    heapSpace,atomBound,atomSpace,queue,fuel,inst,input,valid,mutations,output,eventRoom⟩
  refine ⟨fits,Nat.le_refl _,options.atomBound,?_⟩
  change options.atomLimit≤cellAddress options.heapLimit
  have h:=options.atomBound; unfold cellAddress; omega

theorem named_state (options : Options) (maxToken : Nat) (fits : maxToken<32768) (world : X86.BiosWorld) :
    NamedEvaluationState (Profiles.evaluator options).toEvaluatorRuntime (bounds options maxToken fits)
      (InitialSource.state world) (initialNames world) options.fuel 0 0 0
      (BrowserWarmup.restored options) InitialData.memory [] := by
  refine ⟨state options maxToken fits world,?_⟩
  simp only [initialNames,SourceNames.ofReader,InitialSource.reader,List.append_nil]

/-- All current initialized closures, full state and name/atomic representations
are derived. The source-only certificate remains explicit: its existence and
complete original annotation/mixed-GC compatibility are separate open obligations. -/
theorem certified_eval (options : Options) (maxToken : Nat) (fits : maxToken<32768)
    (world : X86.BiosWorld) (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    {out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {after : SourceNames}
    (source : CertifiedEvalCost metadata ceiling (InitialSource.state world) expression environment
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
    AssemblyLisp.Eval (originalPrimitiveEffects metadata) (InitialSource.state world)
      expression environment out result events ∧
    NamedEvaluationResult (Profiles.evaluator options).toEvaluatorRuntime (bounds options maxToken fits) b
      out after result events cost ceiling (evaluationCall 22 expression environment caller) options.fuel 0
      (BrowserWarmup.restored options) caller InitialData.memory host := by
  exact certified_eval_correctness (Profiles.evaluator options) (bounds options maxToken fits) b metadata ceiling
    (Profiles.copyProfile options) rfl 16 (Profiles.collector_binding options).1
    (Profiles.collector_binding options).2 (Profiles.printer options) (Profiles.printer_bindings options)
    source options.fuel 0 0 0 (BrowserWarmup.restored options) InitialData.memory caller host []
    (inputs options maxToken fits world events cost ceiling caller host heapSpace atomBound atomSpace queue fuel inst input valid mutations output eventRoom)
    (named_state options maxToken fits world)

end SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator
#print axioms SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator.state
#print axioms SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator.inputs
#print axioms SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator.named_state
#print axioms SectorLisp.WasmBridge.RepairedReader.InitializedEvaluator.certified_eval
