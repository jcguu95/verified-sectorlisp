import SectorLispWasm.RepairedEvaluatorRuntime
import SectorLispWasm.RepairedReadRuntime
import SectorLispWasm.RepairedCertifiedMutualSimulation

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm

/- Readable intermediate ORIGINAL-spec/ACTUAL-execution statements. SOURCE certificates
and instance bindings are explicit inputs, never future runs or child correctness.
Current concrete initialization and profiles are supplied separately by
RepairedEvaluatorProfiles and RepairedInitializedEvaluator. Source certificate
existence and original mixed-GC/annotation completeness remain open. -/
/-- The certified source relation implements the ORIGINAL specification and
constructs its ACTUAL caller execution with full state/result/ordered I-O/input.
No recursive machine IH is an input. Source certificate completeness remains open. -/
theorem certified_eval_correctness (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    (profile : EvaluatorCopyProfile env.toEvaluatorRuntime) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (collectorAddress : Nat) (collectorBinding : profile.runtime.inst.funcs[16]?=some collectorAddress)
    (collectorClosure : profile.runtime.funcs[collectorAddress]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (printer : ListRuntime) (printerBindings : EvaluatorPrintBindings env.toEvaluatorRuntime printer)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvalCost metadata ceiling st expression environment out result events cost before after)
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : EvaluationInputs env.toEvaluatorRuntime bounds st events cost ceiling fuel before.finish
      steps pending hits s caller m w dynamic)
    (named : NamedEvaluationState env.toEvaluatorRuntime bounds st before fuel steps pending hits s m dynamic) :
    AssemblyLisp.Eval (originalPrimitiveEffects metadata) st expression environment out result events ∧
    NamedEvaluationResult env.toEvaluatorRuntime bounds b out after result events cost ceiling (evaluationCall 22 expression environment caller) fuel steps s caller m w := by
  exact ⟨certified_eval_original source,
    certified_eval_simulation env bounds b metadata ceiling profile maximum collectorAddress collectorBinding collectorClosure
      printer printerBindings source fuel steps pending hits s m caller w dynamic inputs named⟩

/-- The certified source relation implements the ORIGINAL specification and
constructs its ACTUAL caller execution with full state/result/ordered I-O/input.
No recursive machine IH is an input. Source certificate completeness remains open. -/
theorem certified_evlis_correctness (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    (profile : EvaluatorCopyProfile env.toEvaluatorRuntime) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (collectorAddress : Nat) (collectorBinding : profile.runtime.inst.funcs[16]?=some collectorAddress)
    (collectorClosure : profile.runtime.funcs[collectorAddress]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (printer : ListRuntime) (printerBindings : EvaluatorPrintBindings env.toEvaluatorRuntime printer)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvlisCost metadata ceiling st expression environment out result events cost before after)
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : EvaluationInputs env.toEvaluatorRuntime bounds st events cost ceiling fuel before.finish
      steps pending hits s caller m w dynamic)
    (named : NamedEvaluationState env.toEvaluatorRuntime bounds st before fuel steps pending hits s m dynamic) :
    AssemblyLisp.Evlis (originalPrimitiveEffects metadata) st expression environment out result events ∧
    NamedEvaluationResult env.toEvaluatorRuntime bounds b out after result events cost ceiling (evaluationCall 17 expression environment caller) fuel steps s caller m w := by
  exact ⟨certified_evlis_original source,
    certified_evlis_simulation env bounds b metadata ceiling profile maximum collectorAddress collectorBinding collectorClosure
      printer printerBindings source fuel steps pending hits s m caller w dynamic inputs named⟩

/-- The certified source relation implements the ORIGINAL specification and
constructs its ACTUAL caller execution with full state/result/ordered I-O/input.
No recursive machine IH is an input. Source certificate completeness remains open. -/
theorem certified_evcon_correctness (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    (profile : EvaluatorCopyProfile env.toEvaluatorRuntime) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (collectorAddress : Nat) (collectorBinding : profile.runtime.inst.funcs[16]?=some collectorAddress)
    (collectorClosure : profile.runtime.funcs[collectorAddress]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (printer : ListRuntime) (printerBindings : EvaluatorPrintBindings env.toEvaluatorRuntime printer)
    {st out : AssemblyLisp.EvalState} {expression environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedEvconCost metadata ceiling st expression environment out result events cost before after)
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : EvaluationInputs env.toEvaluatorRuntime bounds st events cost ceiling fuel before.finish
      steps pending hits s caller m w dynamic)
    (named : NamedEvaluationState env.toEvaluatorRuntime bounds st before fuel steps pending hits s m dynamic) :
    AssemblyLisp.Evcon (originalPrimitiveEffects metadata) st expression environment out result events ∧
    NamedEvaluationResult env.toEvaluatorRuntime bounds b out after result events cost ceiling (evaluationCall 18 expression environment caller) fuel steps s caller m w := by
  exact ⟨certified_evcon_original source,
    certified_evcon_simulation env bounds b metadata ceiling profile maximum collectorAddress collectorBinding collectorClosure
      printer printerBindings source fuel steps pending hits s m caller w dynamic inputs named⟩

/-- The certified source relation implements the ORIGINAL specification and
constructs its ACTUAL caller execution with full state/result/ordered I-O/input.
No recursive machine IH is an input. Source certificate completeness remains open. -/
theorem certified_apply_correctness (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    (profile : EvaluatorCopyProfile env.toEvaluatorRuntime) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (collectorAddress : Nat) (collectorBinding : profile.runtime.inst.funcs[16]?=some collectorAddress)
    (collectorClosure : profile.runtime.funcs[collectorAddress]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (printer : ListRuntime) (printerBindings : EvaluatorPrintBindings env.toEvaluatorRuntime printer)
    {st out : AssemblyLisp.EvalState} {function arguments environment result : Ptr} {events : List X86.BiosEvent}
    {cost : Nat} {before after : SourceNames}
    (source : CertifiedApplyCost metadata ceiling st function arguments environment out result events cost before after)
    (fuel : Nat) (steps pending hits : I32) (s : StoreRecord) (m : Memory) (caller : Frame)
    (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (inputs : EvaluationInputs env.toEvaluatorRuntime bounds st events cost ceiling fuel before.finish
      steps pending hits s caller m w dynamic)
    (named : NamedEvaluationState env.toEvaluatorRuntime bounds st before fuel steps pending hits s m dynamic) :
    AssemblyLisp.Apply (originalPrimitiveEffects metadata) st function arguments environment out result events ∧
    NamedEvaluationResult env.toEvaluatorRuntime bounds b out after result events cost ceiling (applyCall function arguments environment caller) fuel steps s caller m w := by
  exact ⟨certified_apply_original source,
    certified_apply_simulation env bounds b metadata ceiling profile maximum collectorAddress collectorBinding collectorClosure
      printer printerBindings source fuel steps pending hits s m caller w dynamic inputs named⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.certified_eval_correctness
#print axioms SectorLisp.WasmBridge.RepairedReader.certified_evlis_correctness
#print axioms SectorLisp.WasmBridge.RepairedReader.certified_evcon_correctness
#print axioms SectorLisp.WasmBridge.RepairedReader.certified_apply_correctness
