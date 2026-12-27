import SectorLispWasm.RepairedPairedOriginalSourceOrdinary
import SectorLispWasm.RepairedExactEvaluationPrefix
import SectorLispWasm.RepairedPairedPreciseOrdinary
import SectorLispWasm.RepairedPairedPreciseOriginalSourceBranches
import SectorLispWasm.RepairedPairedPreciseOrdinary

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- Original frozen all18 Evlis/Apply source children derive validity, saved function
liveness, both frontier/trace facts and current old-prefix closure. Their SAME
paired child contracts construct actual Eval22/native21/application20/native16
and all returns, with full final pairing/map/raw state and observations. Source
peak capacity remains explicit; no application IH or GC identity compatibility
is assumed and neither original mixed order nor metadata family is replaced. -/
theorem paired_precise_evaluation_ordinary_frozen_source (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings) (metadata : PrimitiveSourceMetadata)
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (before middle after : SourceNames) (st st1 st2 : AssemblyLisp.EvalState)
    (function arguments environment values result root : Ptr) (heap : Heap) (next : Nat)
    (first second : List X86.BiosEvent) (firstCost secondCost gcCost : Nat) (ceiling : EvaluationCeiling)
    (valid : HeapInvariant st.data.heap st.data.next) (oldEnvironment : OldPtr st.data.next environment)
    (index : Nat) (node : AssemblyLisp.fetch st (.cell index)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (firstCostSource : NamedEvlisCost metadata st arguments environment st1 values first firstCost before middle)
    (secondCostSource : NamedApplyCost metadata st1 function values environment st2 result second secondCost middle after)
    (collection : HeapCollectCost st.data.next st2.data.heap st2.data.next result heap next root gcCost)
    (peak : st2.data.next+(next-st.data.next)≤ceiling.heap)
    (firstIH : PairedPreciseEvaluationSimulation env bounds b st st1 before middle values first firstCost ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (mapPtr sigma arguments) (mapPtr sigma environment)))
    (secondIH : PairedPreciseEvaluationSimulation env bounds b st1 st2 middle after result second secondCost ceiling
      (fun sigma => RepairedReader.applyCall (mapPtr sigma function) (mapPtr sigma values) (mapPtr sigma environment))) :
    PairedPreciseEvaluationSimulation env bounds b st (AssemblyLisp.collect st2 heap next) before after root (first++second)
      (1+firstCost+secondCost+gcCost) ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (.cell (sigma index)) (mapPtr sigma environment)) := by
  have child:=paired_precise_evaluation_application_frozen_source env bounds b metadata profile maximum address binding closure
    before middle after st st1 st2 function arguments environment values result root heap next first second
    firstCost secondCost gcCost ceiling valid oldEnvironment index node firstCostSource secondCostSource collection
    peak firstIH secondIH
  simpa only [Nat.add_assoc,mapPtr] using
    paired_precise_evaluation_ordinary env bounds b before after st (AssemblyLisp.collect st2 heap next) index function arguments
      environment root (first++second) (firstCost+secondCost+gcCost) ceiling node notQuote notCond child

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evaluation_ordinary_frozen_source
