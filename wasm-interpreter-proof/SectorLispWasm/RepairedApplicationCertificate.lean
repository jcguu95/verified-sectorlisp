import SectorLispWasm.RepairedCopyExistence
import SectorLispWasm.CertifiedSourceProperties

namespace SectorLisp.WasmBridge.RepairedReader.CanonicalGc
open Wasm SlispCompiler.Wasm

/-- Construct the ordinary ORIGINAL application certificate from its two source
children and pure post-Apply representation invariants. GC outcome, compatibility,
tick annotation and final heap resources are derived, never supplied as oracles.
This does not yet derive the child certificates or post-Apply invariants for all programs. -/
theorem application_certificate (metadata : PrimitiveSourceMetadata) (ceiling : EvaluationCeiling)
    {st st1 st2 : AssemblyLisp.EvalState} {address : Nat}
    {function arguments environment values result : Ptr} {first second : List X86.BiosEvent}
    {firstCost secondCost : Nat} {before middle after : SourceNames}
    (node : AssemblyLisp.fetch st (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (firstSource : CertifiedEvlisCost metadata ceiling st arguments environment st1 values first firstCost before middle)
    (secondSource : CertifiedApplyCost metadata ceiling st1 function values environment st2 result second secondCost middle after)
    (fresh : Fresh st2.data.heap st2.data.next) (ordered : HeapOrdered st2.data.heap)
    (order : st.data.next≤st2.data.next) {v : Value} (represented : Represents st2.data.heap result v)
    (capacity : st2.data.next+v.cells≤ceiling.heap) :
    ∃ out next root gcCost,
      CertifiedEvalCost metadata ceiling st (.cell address) environment (AssemblyLisp.collect st2 out next)
        root (first++second) (1+firstCost+secondCost+gcCost) before after ∧
      AssemblyLisp.Eval (originalPrimitiveEffects metadata) st (.cell address) environment
        (AssemblyLisp.collect st2 out next) root (first++second) ∧
      SourceGcCompatibility ceiling st.data.next st2 result out next root ∧
      HeapCollectCost st.data.next st2.data.heap st2.data.next result out next root gcCost ∧
      next≤ceiling.heap ∧ gcCost=1+3*(next-st.data.next) ∧ gcCost≤1+3*v.cells := by
  obtain ⟨out,next,root,cost,compatible,costed,original,lower,upper,ticks,budget⟩:=
    source_exists represented fresh ordered st.data.next order ceiling capacity
  have heapBound : next≤ceiling.heap := by omega
  have resources:=certified_apply_resources secondSource
  have source : CertifiedEvalCost metadata ceiling st (.cell address) environment
      (AssemblyLisp.collect st2 out next) root (first++second)
      (1+firstCost+secondCost+cost) before after :=
    .application node notQuote notCond firstSource secondSource costed compatible ⟨heapBound,resources.atoms⟩
  exact ⟨out,next,root,cost,source,certified_eval_original source,compatible,costed,heapBound,ticks,budget⟩

end SectorLisp.WasmBridge.RepairedReader.CanonicalGc
#print axioms SectorLisp.WasmBridge.RepairedReader.CanonicalGc.application_certificate
