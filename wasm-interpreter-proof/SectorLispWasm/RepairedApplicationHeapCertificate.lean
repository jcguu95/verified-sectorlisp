import SectorLispWasm.RepairedApplicationCertificate
import SectorLispWasm.RepairedCertifiedHeapInvariant

namespace SectorLisp.WasmBridge.RepairedReader.CanonicalGc
open SlispCompiler.Wasm SourceHeap

/-- Construct the ordinary application certificate from its two existing source
children and INITIAL heap/environment validity. Post-Apply freshness, ordering,
frontier growth and finite result representation are derived, not assumed.
Only the scalar copying-space bound remains after the result tree is derived.
Child certificate existence and primitive metadata coherence remain open. -/
theorem application_certificate_from_initial_heap
    (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    {st st1 st2 : AssemblyLisp.EvalState} {address : Nat}
    {function arguments environment values result : Ptr} {first second : List X86.BiosEvent}
    {firstCost secondCost : Nat} {before middle after : SourceNames}
    (node : AssemblyLisp.fetch st (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (firstSource : CertifiedEvlisCost metadata ceiling st arguments environment st1 values first firstCost before middle)
    (secondSource : CertifiedApplyCost metadata ceiling st1 function values environment st2 result second secondCost middle after)
    (valid : HeapInvariant st.data.heap st.data.next) (atoms : AtomicAtoms st)
    (liveEnvironment : OldPtr st.data.next environment) :
    EvalHeapResult st st2 result ∧
    ∃ tree,Represents st2.data.heap result tree ∧
      (st2.data.next+tree.cells≤ceiling.heap →
        ∃ out next root gcCost,
          CertifiedEvalCost metadata ceiling st (.cell address) environment (AssemblyLisp.collect st2 out next)
            root (first++second) (1+firstCost+secondCost+gcCost) before after ∧
          AssemblyLisp.CarFirst.Eval (originalPrimitiveEffects metadata) st (.cell address) environment
            (AssemblyLisp.collect st2 out next) root (first++second) ∧
          EvalHeapResult st (AssemblyLisp.collect st2 out next) root ∧
          SourceGcCompatibility ceiling st.data.next st2 result out next root ∧
          HeapCollectCost st.data.next st2.data.heap st2.data.next result out next root gcCost ∧
          next≤ceiling.heap ∧ gcCost=1+3*(next-st.data.next) ∧ gcCost≤1+3*tree.cells) := by
  have head:=certified_evlis_heap firstSource valid atoms liveEnvironment
  have tail:=certified_apply_heap secondSource head.valid (head.atoms atoms)
    (oldPtr_mono head.growth liveEnvironment)
  have combined:=head.then tail
  obtain ⟨tree,represented⟩:=combined.represents
  refine ⟨combined,tree,represented,?_⟩
  intro capacity
  obtain ⟨out,next,root,gcCost,source,original,compatible,costed,bounded,ticks,budget⟩:=
    application_certificate metadata ceiling node notQuote notCond firstSource secondSource
      tail.valid.fresh tail.valid.ordered combined.growth represented capacity
  have carFirst:=certified_eval_car_first source
  have post:=eval_heap metadata carFirst valid atoms liveEnvironment
  exact ⟨out,next,root,gcCost,source,carFirst,post,compatible,costed,bounded,ticks,budget⟩

/-- An actual outer READ and parse reset supply the initial heap and atomic-map
properties in the preceding application construction. No initial shape or
post-Apply representation oracle is required at this browser source boundary. -/
theorem parsed_application_certificate
    (world : X86.BiosWorld)
    {parsed : AssemblyReader.ReaderState} {root : Ptr} {readEvents : List X86.BiosEvent}
    (readSource : AssemblyReader.Read browserReaderContext (InitialSource.reader world) parsed root readEvents)
    (replacement : Option (List X86.BiosKey))
    (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    {st1 st2 : AssemblyLisp.EvalState} {address : Nat}
    {function arguments values result : Ptr} {first second : List X86.BiosEvent}
    {firstCost secondCost : Nat} {before middle after : SourceNames}
    (node : AssemblyLisp.fetch (ParseBoundary.source parsed.eval replacement) (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (firstSource : CertifiedEvlisCost metadata ceiling (ParseBoundary.source parsed.eval replacement)
      arguments (.atom 0) st1 values first firstCost before middle)
    (secondSource : CertifiedApplyCost metadata ceiling st1 function values (.atom 0)
      st2 result second secondCost middle after) :
    EvalHeapResult (ParseBoundary.source parsed.eval replacement) st2 result ∧
    ∃ tree,Represents st2.data.heap result tree ∧
      (st2.data.next+tree.cells≤ceiling.heap →
        ∃ out next copied gcCost,
          CertifiedEvalCost metadata ceiling (ParseBoundary.source parsed.eval replacement)
            (.cell address) (.atom 0) (AssemblyLisp.collect st2 out next)
            copied (first++second) (1+firstCost+secondCost+gcCost) before after ∧
          AssemblyLisp.CarFirst.Eval (originalPrimitiveEffects metadata)
            (ParseBoundary.source parsed.eval replacement) (.cell address) (.atom 0)
            (AssemblyLisp.collect st2 out next) copied (first++second) ∧
          EvalHeapResult (ParseBoundary.source parsed.eval replacement) (AssemblyLisp.collect st2 out next) copied ∧
          SourceGcCompatibility ceiling parsed.eval.data.next st2 result out next copied ∧
          HeapCollectCost parsed.eval.data.next st2.data.heap st2.data.next result out next copied gcCost ∧
          next≤ceiling.heap ∧ gcCost=1+3*(next-parsed.eval.data.next) ∧ gcCost≤1+3*tree.cells) := by
  obtain ⟨valid,atoms,live⟩:=parsed_evaluator_invariants world readSource
  exact application_certificate_from_initial_heap metadata ceiling node notQuote notCond
    firstSource secondSource valid atoms True.intro

end SectorLisp.WasmBridge.RepairedReader.CanonicalGc
#print axioms SectorLisp.WasmBridge.RepairedReader.CanonicalGc.application_certificate_from_initial_heap
#print axioms SectorLisp.WasmBridge.RepairedReader.CanonicalGc.parsed_application_certificate
