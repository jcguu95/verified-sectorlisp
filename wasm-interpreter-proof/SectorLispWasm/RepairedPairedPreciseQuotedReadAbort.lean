import SectorLispWasm.RepairedPairedPreciseApplicationAbort
import SectorLispWasm.RepairedPairedPreciseEvlis

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm

/-- A genuine nonempty argument list evaluates its original QUOTE head and NIL
tail, allocates the real value list and returns native17. Both precise children
are constructed here; source liveness and allocation bounds remain explicit. -/
theorem paired_precise_evlis_single_quote (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (names : SourceNames) (effects : AssemblyLisp.PrimitiveEffects) (st : AssemblyLisp.EvalState)
    (arguments environment quoted value rest : Ptr) (quoteIndex : Nat) (ceiling : EvaluationCeiling)
    (different : arguments≠.atom 0)
    (found : AssemblyLisp.fetch st arguments=some (.cell quoteIndex,.atom 0))
    (quote : AssemblyLisp.fetch st (.cell quoteIndex)=some (.atom 12,quoted))
    (selected : AssemblyLisp.fetch st quoted=some (value,rest))
    (oldEnvironment : OldPtr st.data.next environment) (oldValue : OldPtr st.data.next value)
    (allocationBound : st.data.next+1≤ceiling.heap) :
    PairedPreciseEvaluationSimulation env bounds b st (AssemblyLisp.alloc st value (.atom 0)) names names
      (.cell st.data.next) [] 4 ceiling
      (fun sigma => RepairedReader.evaluationCall 17 (mapPtr sigma arguments) (mapPtr sigma environment)) := by
  simpa only [List.nil_append] using
    paired_precise_evaluation_evlis_cons env bounds b names names names st st st arguments (.cell quoteIndex)
      (.atom 0) environment value (.atom 0) [] [] 1 1 ceiling different found (by trivial) oldEnvironment
      oldValue (Nat.le_refl _) (SourceWorldEffects.refl st.world) allocationBound
      (paired_precise_eval_quote env bounds b names effects st quoteIndex environment quoted value rest ceiling quote selected)
      (paired_precise_evlis_nil env bounds b names st environment ceiling)

/-- A real nonempty original quoted argument list is allocated before READ19/31.
Every original finite READ parser branch and both successful children are
constructed without an IH; their full returned heap/names/map/I/O/input survive
actual application20/collect16/copy15 zero-fuel abort. Initial source/physical/
host representation and protected field domain remain explicit. -/
theorem paired_precise_original_read_quote_collector_zero_abort (env : RepairedReader.EvaluatorRuntime)
    (bounds : ScanBounds) (b : HostBindings) (abort : EvaluatorAbortRuntime env)
    (profile : RepairedReader.EvaluatorCopyProfile env) (address : Nat)
    (binding : env.inst.funcs[16]?=some address)
    (closure : env.funcs[address]?=some (.funcNative env.inst (.tf [.i32,.i32] [.i32])
      [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (metadata : PrimitiveSourceMetadata) (effects : AssemblyLisp.PrimitiveEffects)
    (before after : SourceNames) (st out : AssemblyLisp.EvalState)
    (arguments environment quoted value rest result : Ptr) (quoteIndex : Nat)
    (events : List X86.BiosEvent) (readCost : Nat) (ceiling : EvaluationCeiling)
    (different : arguments≠.atom 0)
    (found : AssemblyLisp.fetch st arguments=some (.cell quoteIndex,.atom 0))
    (quote : AssemblyLisp.fetch st (.cell quoteIndex)=some (.atom 12,quoted))
    (selected : AssemblyLisp.fetch st quoted=some (value,rest))
    (oldEnvironment : OldPtr st.data.next environment) (oldValue : OldPtr st.data.next value)
    (allocationBound : st.data.next+1≤ceiling.heap)
    (read : NamedReadCost metadata (AssemblyLisp.alloc st value (.atom 0)) (.cell st.data.next) value environment
      out result events readCost before after)
    (heapBound : out.data.next≤ceiling.heap) (atomBound : after.finish≤ceiling.atoms)
    (below : ∀ symbol p q,st.atomicFields symbol=some (p,q) → symbol+3<before.finish) :
    ∀ (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
      (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte)),
      PairedEvaluationState st actual sigma before →
      RawRecordExactEvaluationInputs env bounds actual events (4+(readCost+1)) ceiling before
        fuel steps pending hits s caller m w dynamic → fuel=4+(readCost+1) →
      PairedApplicationCollectorAbortResult env bounds b st out sigma after (.atom 23) arguments environment result
        events (4+(readCost+1)) ceiling steps s caller m w := by
  have valueList : AssemblyLisp.fetch (AssemblyLisp.alloc st value (.atom 0)) (.cell st.data.next)=some (value,.atom 0) := by
    simp [AssemblyLisp.fetch,AssemblyLisp.alloc,Lisp.alloc,write]
  simpa only [List.nil_append] using
    paired_precise_original_read_collector_zero_abort env bounds b abort profile address binding closure metadata before before after
      st (AssemblyLisp.alloc st value (.atom 0)) out arguments environment (.cell st.data.next) result value (.atom 0) [] events
      4 readCost ceiling oldEnvironment (by simp [AssemblyLisp.alloc,Lisp.alloc]) (SourceWorldEffects.refl st.world)
      (paired_precise_evlis_single_quote env bounds b before effects st arguments environment quoted value rest quoteIndex
        ceiling different found quote selected oldEnvironment oldValue allocationBound)
      read valueList heapBound atomBound below

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_single_quote
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_original_read_quote_collector_zero_abort
