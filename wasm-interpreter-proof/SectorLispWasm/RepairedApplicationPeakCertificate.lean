import SectorLispWasm.RepairedApplicationHeapCertificate

namespace SectorLisp.WasmBridge.RepairedReader.CanonicalGc
open SlispCompiler.Wasm SourceHeap

/-- A finite ORIGINAL car-first application obtains its exact source certificate
from the two source children, initial heap/environment invariants and its own
source collection. Post-Apply tree/shape, GC compatibility and tick annotation
are derived. Capacity is the actual copy peak, not the entire returned tree.
This supplies the parent induction step, not global child-certificate existence. -/
theorem application_certificate_of_source_collection
    (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    {st st1 st2 : AssemblyLisp.EvalState} {address : Nat}
    {function arguments environment values result root : Ptr} {first second : List X86.BiosEvent}
    {firstCost secondCost next : Nat} {out : Heap} {before middle after : SourceNames}
    (node : AssemblyLisp.fetch st (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (firstSource : CertifiedEvlisCost metadata ceiling st arguments environment st1 values first firstCost before middle)
    (secondSource : CertifiedApplyCost metadata ceiling st1 function values environment st2 result second secondCost middle after)
    (collected : AssemblyLisp.CarFirstHeapCollect st.data.next st2.data.heap st2.data.next result out next root)
    (valid : HeapInvariant st.data.heap st.data.next) (atoms : AtomicAtoms st)
    (liveEnvironment : OldPtr st.data.next environment)
    (peak : st2.data.next+(next-st.data.next)≤ceiling.heap) :
    ∃ gcCost,
      CertifiedEvalCost metadata ceiling st (.cell address) environment (AssemblyLisp.collect st2 out next)
        root (first++second) (1+firstCost+secondCost+gcCost) before after ∧
      AssemblyLisp.CarFirst.Eval (originalPrimitiveEffects metadata) st (.cell address) environment
        (AssemblyLisp.collect st2 out next) root (first++second) ∧
      EvalHeapResult st (AssemblyLisp.collect st2 out next) root ∧
      SourceGcCompatibility ceiling st.data.next st2 result out next root ∧
      HeapCollectCost st.data.next st2.data.heap st2.data.next result out next root gcCost ∧
      next≤ceiling.heap ∧ gcCost=1+3*(next-st.data.next) := by
  have head:=certified_evlis_heap firstSource valid atoms liveEnvironment
  have tail:=certified_apply_heap secondSource head.valid (head.atoms atoms)
    (oldPtr_mono head.growth liveEnvironment)
  have combined:=head.then tail
  obtain ⟨tree,represented⟩:=combined.represents
  have compatible : SourceGcCompatibility ceiling st.data.next st2 result out next root :=
    ⟨collected,tail.valid.ordered,combined.growth,tree,represented,peak⟩
  obtain ⟨gcCost,costed⟩:=heap_collect_cost_exists (AssemblyLisp.car_first_heap_collect_erases collected)
  have ticks:=heap_collect_cost_ticks costed
  have heapBound : next≤ceiling.heap := by have order:=combined.growth; omega
  have source : CertifiedEvalCost metadata ceiling st (.cell address) environment
      (AssemblyLisp.collect st2 out next) root (first++second)
      (1+firstCost+secondCost+gcCost) before after :=
    .application node notQuote notCond firstSource secondSource costed compatible
      ⟨heapBound,(certified_apply_resources secondSource).atoms⟩
  have original:=certified_eval_car_first source
  exact ⟨gcCost,source,original,eval_heap metadata original valid atoms liveEnvironment,
    compatible,costed,heapBound,ticks.2⟩

/-- Outer READ and the real source reset boundary discharge initial heap/atomic
invariants for the exact original application parent step. The source collection
and scalar peak budget are explicit; no parent certificate or GC cost is supplied. -/
theorem parsed_application_certificate_of_source_collection
    (world : X86.BiosWorld)
    {parsed : AssemblyReader.ReaderState} {readRoot : Ptr} {readEvents : List X86.BiosEvent}
    (readSource : AssemblyReader.Read browserReaderContext (InitialSource.reader world) parsed readRoot readEvents)
    (replacement : Option (List X86.BiosKey))
    (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    {st1 st2 : AssemblyLisp.EvalState} {address : Nat}
    {function arguments values result root : Ptr} {first second : List X86.BiosEvent}
    {firstCost secondCost next : Nat} {out : Heap} {before middle after : SourceNames}
    (node : AssemblyLisp.fetch (ParseBoundary.source parsed.eval replacement) (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (firstSource : CertifiedEvlisCost metadata ceiling (ParseBoundary.source parsed.eval replacement)
      arguments (.atom 0) st1 values first firstCost before middle)
    (secondSource : CertifiedApplyCost metadata ceiling st1 function values (.atom 0)
      st2 result second secondCost middle after)
    (collected : AssemblyLisp.CarFirstHeapCollect parsed.eval.data.next st2.data.heap st2.data.next result out next root)
    (peak : st2.data.next+(next-parsed.eval.data.next)≤ceiling.heap) :
    ∃ gcCost,
      CertifiedEvalCost metadata ceiling (ParseBoundary.source parsed.eval replacement) (.cell address) (.atom 0)
        (AssemblyLisp.collect st2 out next) root (first++second)
        (1+firstCost+secondCost+gcCost) before after ∧
      AssemblyLisp.CarFirst.Eval (originalPrimitiveEffects metadata)
        (ParseBoundary.source parsed.eval replacement) (.cell address) (.atom 0)
        (AssemblyLisp.collect st2 out next) root (first++second) ∧
      EvalHeapResult (ParseBoundary.source parsed.eval replacement) (AssemblyLisp.collect st2 out next) root ∧
      SourceGcCompatibility ceiling parsed.eval.data.next st2 result out next root ∧
      HeapCollectCost parsed.eval.data.next st2.data.heap st2.data.next result out next root gcCost ∧
      next≤ceiling.heap ∧ gcCost=1+3*(next-parsed.eval.data.next) := by
  obtain ⟨valid,atoms,live⟩:=parsed_evaluator_invariants world readSource
  exact application_certificate_of_source_collection metadata ceiling node notQuote notCond
    firstSource secondSource collected valid atoms True.intro peak

end SectorLisp.WasmBridge.RepairedReader.CanonicalGc
#print axioms SectorLisp.WasmBridge.RepairedReader.CanonicalGc.application_certificate_of_source_collection
#print axioms SectorLisp.WasmBridge.RepairedReader.CanonicalGc.parsed_application_certificate_of_source_collection
