import SectorLispWasm.RepairedCertifiedCorrectness
import SectorLispWasm.RepairedCertifiedHeapInvariant

namespace SectorLisp.WasmBridge.RepairedReader
open Wasm SlispCompiler.Wasm SourceHeap

/- Extend the existing actual-WASM result with derived source heap validity,
prefix preservation and a finite returned tree. The SAME source certificate
and physical execution inputs are retained. Initial heap/environment validity
are explicit; certificate existence and every-node memory coherence remain open. -/
theorem certified_eval_correctness_with_heap (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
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
    (valid : HeapInvariant st.data.heap st.data.next) (atoms : AtomicAtoms st)
    (liveEnvironment : OldPtr st.data.next environment)
    (named : NamedEvaluationState env.toEvaluatorRuntime bounds st before fuel steps pending hits s m dynamic) :
    AssemblyLisp.Eval (originalPrimitiveEffects metadata) st expression environment out result events ∧
    NamedEvaluationResult env.toEvaluatorRuntime bounds b out after result events cost ceiling (evaluationCall 22 expression environment caller) fuel steps s caller m w ∧
    EvalHeapResult st out result ∧ ∃ tree,Represents out.data.heap result tree := by
  have execution:=certified_eval_correctness env bounds b metadata ceiling profile maximum collectorAddress
    collectorBinding collectorClosure printer printerBindings source fuel steps pending hits s m caller w dynamic inputs named
  have heap:=certified_eval_heap source valid atoms liveEnvironment
  exact ⟨execution.1,execution.2,heap,heap.represents⟩

theorem certified_evlis_correctness_with_heap (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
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
    (valid : HeapInvariant st.data.heap st.data.next) (atoms : AtomicAtoms st)
    (liveEnvironment : OldPtr st.data.next environment)
    (named : NamedEvaluationState env.toEvaluatorRuntime bounds st before fuel steps pending hits s m dynamic) :
    AssemblyLisp.Evlis (originalPrimitiveEffects metadata) st expression environment out result events ∧
    NamedEvaluationResult env.toEvaluatorRuntime bounds b out after result events cost ceiling (evaluationCall 17 expression environment caller) fuel steps s caller m w ∧
    EvalHeapResult st out result ∧ ∃ tree,Represents out.data.heap result tree := by
  have execution:=certified_evlis_correctness env bounds b metadata ceiling profile maximum collectorAddress
    collectorBinding collectorClosure printer printerBindings source fuel steps pending hits s m caller w dynamic inputs named
  have heap:=certified_evlis_heap source valid atoms liveEnvironment
  exact ⟨execution.1,execution.2,heap,heap.represents⟩

theorem certified_evcon_correctness_with_heap (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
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
    (valid : HeapInvariant st.data.heap st.data.next) (atoms : AtomicAtoms st)
    (liveEnvironment : OldPtr st.data.next environment)
    (named : NamedEvaluationState env.toEvaluatorRuntime bounds st before fuel steps pending hits s m dynamic) :
    AssemblyLisp.Evcon (originalPrimitiveEffects metadata) st expression environment out result events ∧
    NamedEvaluationResult env.toEvaluatorRuntime bounds b out after result events cost ceiling (evaluationCall 18 expression environment caller) fuel steps s caller m w ∧
    EvalHeapResult st out result ∧ ∃ tree,Represents out.data.heap result tree := by
  have execution:=certified_evcon_correctness env bounds b metadata ceiling profile maximum collectorAddress
    collectorBinding collectorClosure printer printerBindings source fuel steps pending hits s m caller w dynamic inputs named
  have heap:=certified_evcon_heap source valid atoms liveEnvironment
  exact ⟨execution.1,execution.2,heap,heap.represents⟩

theorem certified_apply_correctness_with_heap (env : CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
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
    (valid : HeapInvariant st.data.heap st.data.next) (atoms : AtomicAtoms st)
    (liveEnvironment : OldPtr st.data.next environment)
    (named : NamedEvaluationState env.toEvaluatorRuntime bounds st before fuel steps pending hits s m dynamic) :
    AssemblyLisp.Apply (originalPrimitiveEffects metadata) st function arguments environment out result events ∧
    NamedEvaluationResult env.toEvaluatorRuntime bounds b out after result events cost ceiling (applyCall function arguments environment caller) fuel steps s caller m w ∧
    EvalHeapResult st out result ∧ ∃ tree,Represents out.data.heap result tree := by
  have execution:=certified_apply_correctness env bounds b metadata ceiling profile maximum collectorAddress
    collectorBinding collectorClosure printer printerBindings source fuel steps pending hits s m caller w dynamic inputs named
  have heap:=certified_apply_heap source valid atoms liveEnvironment
  exact ⟨execution.1,execution.2,heap,heap.represents⟩

end SectorLisp.WasmBridge.RepairedReader
#print axioms SectorLisp.WasmBridge.RepairedReader.certified_eval_correctness_with_heap
#print axioms SectorLisp.WasmBridge.RepairedReader.certified_evlis_correctness_with_heap
#print axioms SectorLisp.WasmBridge.RepairedReader.certified_evcon_correctness_with_heap
#print axioms SectorLisp.WasmBridge.RepairedReader.certified_apply_correctness_with_heap
