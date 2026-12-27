import SectorLispWasm.RepairedPairedEvlisTailPrintHostFailure
import SectorLispWasm.RepairedPairedPreciseOriginalSourceOrdinary
import SectorLispWasm.RepairedPairedPreciseQuotedReadAbort
import SectorLispWasm.RepairedPairedPreciseFrozenRead

namespace SectorLisp.WasmBridge.RawGcBoundary
open RepairedReader Wasm SlispCompiler.Wasm
set_option maxHeartbeats 4000000

/-- The original named full Eval source, including the real collector result.
Used to derive its ordered I/O trace; no machine execution or metadata replacement. -/
private theorem original_read_quote_named_source
    (metadata : PrimitiveSourceMetadata) (before after : SourceNames) (st out : AssemblyLisp.EvalState)
    (arguments environment quoted value rest result root : Ptr) (quoteIndex index : Nat)
    (heap : Heap) (next : Nat) (events : List X86.BiosEvent) (readCost gcCost : Nat)
    (node : AssemblyLisp.fetch st (.cell index)=some (.atom 23,arguments))
    (different : arguments≠.atom 0)
    (found : AssemblyLisp.fetch st arguments=some (.cell quoteIndex,.atom 0))
    (quote : AssemblyLisp.fetch st (.cell quoteIndex)=some (.atom 12,quoted))
    (selected : AssemblyLisp.fetch st quoted=some (value,rest))
    (read : NamedReadCost metadata (AssemblyLisp.alloc st value (.atom 0)) (.cell st.data.next) value environment
      out result events readCost before after)
    (collection : HeapCollectCost st.data.next out.data.heap out.data.next result heap next root gcCost) :
    NamedEvalCost metadata st (.cell index) environment (AssemblyLisp.collect out heap next) root events
      (1+4+(readCost+1)+gcCost) before after := by
  have valueList : AssemblyLisp.fetch (AssemblyLisp.alloc st value (.atom 0)) (.cell st.data.next)=some (value,.atom 0) := by
    simp [AssemblyLisp.fetch,AssemblyLisp.alloc,Lisp.alloc,write]
  have firstSource : NamedEvlisCost metadata st arguments environment (AssemblyLisp.alloc st value (.atom 0))
      (.cell st.data.next) [] 4 before before := by
    simpa only [List.nil_append] using
      NamedEvlisCost.cons different found (NamedEvalCost.quoted quote selected) (NamedEvlisCost.nil st environment before)
  have secondSource : NamedApplyCost metadata (AssemblyLisp.alloc st value (.atom 0)) (.atom 23) (.cell st.data.next)
      environment out result events (readCost+1) before after := by
    simpa only [Nat.add_comm] using NamedApplyCost.read (by rfl) valueList read
  simpa only [List.nil_append] using
    NamedEvalCost.application node (by decide) (by decide) firstSource secondSource collection

/-- Full Eval22 READ success from genuine ORIGINAL QUOTE/NIL/alloc, finite READ
and original collector witnesses. No successful child IH, future target state/run
or GC identity premise. Original metadata, protected fields, source validity and
peak/initial representation duties stay explicit. Aided by Muse Spark and Codex. -/
theorem paired_precise_eval_original_read_quote_correct
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (metadata : PrimitiveSourceMetadata) (effects : AssemblyLisp.PrimitiveEffects)
    (before after : SourceNames) (st out : AssemblyLisp.EvalState)
    (arguments environment quoted value rest result root : Ptr) (quoteIndex index : Nat)
    (heap : Heap) (next : Nat) (events : List X86.BiosEvent) (readCost gcCost : Nat) (ceiling : EvaluationCeiling)
    (valid : HeapInvariant st.data.heap st.data.next)
    (node : AssemblyLisp.fetch st (.cell index)=some (.atom 23,arguments))
    (different : arguments≠.atom 0)
    (found : AssemblyLisp.fetch st arguments=some (.cell quoteIndex,.atom 0))
    (quote : AssemblyLisp.fetch st (.cell quoteIndex)=some (.atom 12,quoted))
    (selected : AssemblyLisp.fetch st quoted=some (value,rest))
    (oldEnvironment : OldPtr st.data.next environment) (oldValue : OldPtr st.data.next value)
    (allocationBound : st.data.next+1≤ceiling.heap)
    (read : NamedReadCost metadata (AssemblyLisp.alloc st value (.atom 0)) (.cell st.data.next) value environment
      out result events readCost before after)
    (heapBound : out.data.next≤ceiling.heap) (atomBound : after.finish≤ceiling.atoms)
    (below : ∀ symbol p q,st.atomicFields symbol=some (p,q) → symbol+3<before.finish)
    (collection : HeapCollectCost st.data.next out.data.heap out.data.next result heap next root gcCost)
    (peak : out.data.next+(next-st.data.next)≤ceiling.heap) :
    PairedPreciseEvaluationSimulation env bounds b st (AssemblyLisp.collect out heap next) before after root events
      (1+4+(readCost+1)+gcCost) ceiling
      (fun sigma => RepairedReader.evaluationCall 22 (.cell (sigma index)) (mapPtr sigma environment)) := by
  have valueList : AssemblyLisp.fetch (AssemblyLisp.alloc st value (.atom 0)) (.cell st.data.next)=some (value,.atom 0) := by
    simp [AssemblyLisp.fetch,AssemblyLisp.alloc,Lisp.alloc,write]
  have firstSource : NamedEvlisCost metadata st arguments environment (AssemblyLisp.alloc st value (.atom 0))
      (.cell st.data.next) [] 4 before before := by
    simpa only [List.nil_append] using
      NamedEvlisCost.cons different found (NamedEvalCost.quoted quote selected) (NamedEvlisCost.nil st environment before)
  have secondSource : NamedApplyCost metadata (AssemblyLisp.alloc st value (.atom 0)) (.atom 23) (.cell st.data.next)
      environment out result events (readCost+1) before after := by
    simpa only [Nat.add_comm] using NamedApplyCost.read (by rfl) valueList read
  have readIH:=paired_precise_evaluation_frozen_read env bounds b read (symbol:=23) (by rfl) valueList
    ceiling heapBound atomBound below
  simpa only [List.nil_append] using
    paired_precise_evaluation_ordinary_frozen_source env bounds b metadata profile maximum address binding closure
      before before after st (AssemblyLisp.alloc st value (.atom 0)) out (.atom 23) arguments environment
      (.cell st.data.next) result root heap next [] events 4 (readCost+1) gcCost ceiling valid oldEnvironment
      index node (by decide) (by decide) firstSource secondSource collection peak
      (paired_precise_evlis_single_quote env bounds b before effects st arguments environment quoted value rest quoteIndex
        ceiling different found quote selected oldEnvironment oldValue allocationBound) readIH

/-- A full source-constructed ORIGINAL finite READ Eval22 head precedes the
actual Evlis17 saved-tail/genuine QUOTE/PRINT dotted atomic-tail host fault.
No successful-head or failed-tail IH; all FOUR raw stores, BOTH saved maps,
collector metadata, current names/input and ordered I/O survive. The source
collector derives the frontier and the named full Eval source derives its trace;
neither is an extra input premise. -/
theorem paired_precise_evlis_original_read_quote_head_print_dotted_tail_host_limit_failure
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (before names : SourceNames) (effects : AssemblyLisp.PrimitiveEffects) (st readOut : AssemblyLisp.EvalState)
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (metadata : PrimitiveSourceMetadata)
    (readArguments readQuoted readValue readRest readResult : Ptr) (readQuoteIndex readIndex : Nat)
    (heap : Heap) (next readCost gcCost : Nat)
    (index : Nat) (arguments environment quoted rest head : Ptr) (quoteIndex valueIndex offset : Nat)
    (cellFound : (AssemblyLisp.collect readOut heap next).data.heap valueIndex=some (head,.atom offset)) (tailDifferent : offset≠0) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch (AssemblyLisp.collect readOut heap next) (.cell index)=some (.atom 28,arguments))
    (different : arguments≠.atom 0)
    (found : AssemblyLisp.fetch (AssemblyLisp.collect readOut heap next) arguments=some (.cell quoteIndex,.atom 0))
    (quote : AssemblyLisp.fetch (AssemblyLisp.collect readOut heap next) (.cell quoteIndex)=some (.atom 12,quoted))
    (selected : AssemblyLisp.fetch (AssemblyLisp.collect readOut heap next) quoted=some (.cell valueIndex,rest))
    (oldEnvironment : OldPtr st.data.next environment) (oldValue : OldPtr (AssemblyLisp.collect readOut heap next).data.next (.cell valueIndex)) (allocationBound : (AssemblyLisp.collect readOut heap next).data.next+1≤ceiling.heap)
    (middle : AssemblyPrinter.PrintRegisters) (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (headSource : PrintObjectCost browserPrintContext (AssemblyLisp.alloc (AssemblyLisp.collect readOut heap next) (.cell valueIndex) (.atom 0)) names.spelling head
      (AssemblyPrinter.putCharacter ⟨28,X86.encodePtr environment⟩ 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte)
    (spelling : names.spelling offset=some (printed++byte::tailName)) (event : Bool)
    (outerArguments savedTail : Ptr) (outerDifferent : outerArguments≠.atom 0)
    (outerFound : AssemblyLisp.fetch (AssemblyLisp.collect readOut heap next) outerArguments=some (.cell index,savedTail))
    (parentArguments headValue : Ptr) (headEvents : List X86.BiosEvent)
    (parentDifferent : parentArguments≠.atom 0)
    (parentFound : AssemblyLisp.fetch st parentArguments=some ((.cell readIndex),outerArguments))
    (oldTail : OldPtr st.data.next outerArguments)
    (valid : HeapInvariant st.data.heap st.data.next)
    (readNode : AssemblyLisp.fetch st (.cell readIndex)=some (.atom 23,readArguments))
    (readDifferent : readArguments≠.atom 0)
    (readFound : AssemblyLisp.fetch st readArguments=some (.cell readQuoteIndex,.atom 0))
    (readQuote : AssemblyLisp.fetch st (.cell readQuoteIndex)=some (.atom 12,readQuoted))
    (readSelected : AssemblyLisp.fetch st readQuoted=some (readValue,readRest))
    (readOldValue : OldPtr st.data.next readValue) (readAllocation : st.data.next+1≤ceiling.heap)
    (readSource : NamedReadCost metadata (AssemblyLisp.alloc st readValue (.atom 0)) (.cell st.data.next) readValue environment
      readOut readResult headEvents readCost before names)
    (readHeapBound : readOut.data.next≤ceiling.heap) (readAtomBound : names.finish≤ceiling.atoms)
    (below : ∀ symbol p q,st.atomicFields symbol=some (p,q) → symbol+3<before.finish)
    (collection : HeapCollectCost st.data.next readOut.data.heap readOut.data.next readResult heap next headValue gcCost)
    (peak : readOut.data.next+(next-st.data.next)≤ceiling.heap)
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma before)
    (inputs : RawRecordExactEvaluationInputs env bounds actual headEvents (1+(1+4+(readCost+1)+gcCost)+6) ceiling before
      fuel steps pending hits s caller m w dynamic)
    (enough : 1+(1+4+(readCost+1)+gcCost)+6+headCost+3+(printed.length+2)≤fuel)
    (outputRoom : w.output.length+(headEvents.filterMap biosOutput).length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+headEvents.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+headEvents.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(headEvents.filterMap biosOutput).length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    PairedEvlisTailPrintHostFaultResult env bounds b printer st (AssemblyLisp.collect readOut heap next) (AssemblyLisp.alloc (AssemblyLisp.collect readOut heap next) (.cell valueIndex) (.atom 0))
      sigma names parentArguments environment headValue headEvents (1+4+(readCost+1)+gcCost) headRequests headCost printed byte event
      true fuel ceiling steps s caller m w := by
  have frontier : st.data.next≤(AssemblyLisp.collect readOut heap next).data.next := by
    cases collection <;> simp [AssemblyLisp.collect]
  have headTrace:=named_eval_source_trace
    (original_read_quote_named_source metadata before names st readOut readArguments environment readQuoted readValue readRest
      readResult headValue readQuoteIndex readIndex heap next headEvents readCost gcCost readNode readDifferent readFound
      readQuote readSelected readSource collection)
  have headIH:=paired_precise_eval_original_read_quote_correct env bounds b profile maximum address binding closure
    metadata effects before names st readOut readArguments environment readQuoted readValue readRest readResult headValue
    readQuoteIndex readIndex heap next headEvents readCost gcCost ceiling valid readNode readDifferent readFound readQuote readSelected
    oldEnvironment readOldValue readAllocation readSource readHeapBound readAtomBound below collection peak
  exact paired_precise_evlis_completed_head_print_dotted_tail_host_limit_failure env bounds b printer bindings before names effects st (AssemblyLisp.collect readOut heap next)
    index arguments environment quoted rest head quoteIndex valueIndex offset cellFound tailDifferent ceiling node different found quote selected
    oldEnvironment oldValue allocationBound middle headRequests headCost headSource printed byte tailName spelling event
    outerArguments savedTail outerDifferent outerFound parentArguments (.cell readIndex) headValue headEvents
    (1+4+(readCost+1)+gcCost) parentDifferent parentFound oldTail frontier headTrace headIH
    actual sigma fuel steps pending hits s m caller w dynamic paired inputs enough outputRoom eventRoom full

/-- A full source-constructed ORIGINAL finite READ Eval22 head precedes the
actual Evlis17 saved-tail/genuine QUOTE/PRINT cons atomic-tail host fault.
No successful-head or failed-tail IH; all FOUR raw stores, BOTH saved maps,
collector metadata, current names/input and ordered I/O survive. The source
collector derives the frontier and the named full Eval source derives its trace;
neither is an extra input premise. -/
theorem paired_precise_evlis_original_read_quote_head_print_cons_tail_host_limit_failure
    (env : RepairedReader.EvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (printer : ListRuntime) (bindings : RepairedReader.EvaluatorPrintBindings env printer)
    (before names : SourceNames) (effects : AssemblyLisp.PrimitiveEffects) (st readOut : AssemblyLisp.EvalState)
    (profile : RepairedReader.EvaluatorCopyProfile env) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (address : Nat) (binding : profile.runtime.inst.funcs[16]?=some address)
    (closure : profile.runtime.funcs[address]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (metadata : PrimitiveSourceMetadata)
    (readArguments readQuoted readValue readRest readResult : Ptr) (readQuoteIndex readIndex : Nat)
    (heap : Heap) (next readCost gcCost : Nat)
    (index : Nat) (arguments environment quoted rest head : Ptr) (quoteIndex valueIndex tailIndex offset : Nat) (cellTail : Ptr)
    (cellFound : (AssemblyLisp.collect readOut heap next).data.heap valueIndex=some (head,.cell tailIndex))
    (tailFound : (AssemblyLisp.alloc (AssemblyLisp.collect readOut heap next) (.cell valueIndex) (.atom 0)).data.heap tailIndex=some (.atom offset,cellTail)) (ceiling : EvaluationCeiling)
    (node : AssemblyLisp.fetch (AssemblyLisp.collect readOut heap next) (.cell index)=some (.atom 28,arguments))
    (different : arguments≠.atom 0)
    (found : AssemblyLisp.fetch (AssemblyLisp.collect readOut heap next) arguments=some (.cell quoteIndex,.atom 0))
    (quote : AssemblyLisp.fetch (AssemblyLisp.collect readOut heap next) (.cell quoteIndex)=some (.atom 12,quoted))
    (selected : AssemblyLisp.fetch (AssemblyLisp.collect readOut heap next) quoted=some (.cell valueIndex,rest))
    (oldEnvironment : OldPtr st.data.next environment) (oldValue : OldPtr (AssemblyLisp.collect readOut heap next).data.next (.cell valueIndex)) (allocationBound : (AssemblyLisp.collect readOut heap next).data.next+1≤ceiling.heap)
    (middle : AssemblyPrinter.PrintRegisters) (headRequests : List X86.TeletypeRequest) (headCost : Nat)
    (headSource : PrintObjectCost browserPrintContext (AssemblyLisp.alloc (AssemblyLisp.collect readOut heap next) (.cell valueIndex) (.atom 0)) names.spelling head
      (AssemblyPrinter.putCharacter ⟨28,X86.encodePtr environment⟩ 40) middle headRequests headCost)
    (printed : List X86.Byte) (byte : X86.Byte) (tailName : List X86.Byte)
    (spelling : names.spelling offset=some (printed++byte::tailName)) (event : Bool)
    (outerArguments savedTail : Ptr) (outerDifferent : outerArguments≠.atom 0)
    (outerFound : AssemblyLisp.fetch (AssemblyLisp.collect readOut heap next) outerArguments=some (.cell index,savedTail))
    (parentArguments headValue : Ptr) (headEvents : List X86.BiosEvent)
    (parentDifferent : parentArguments≠.atom 0)
    (parentFound : AssemblyLisp.fetch st parentArguments=some ((.cell readIndex),outerArguments))
    (oldTail : OldPtr st.data.next outerArguments)
    (valid : HeapInvariant st.data.heap st.data.next)
    (readNode : AssemblyLisp.fetch st (.cell readIndex)=some (.atom 23,readArguments))
    (readDifferent : readArguments≠.atom 0)
    (readFound : AssemblyLisp.fetch st readArguments=some (.cell readQuoteIndex,.atom 0))
    (readQuote : AssemblyLisp.fetch st (.cell readQuoteIndex)=some (.atom 12,readQuoted))
    (readSelected : AssemblyLisp.fetch st readQuoted=some (readValue,readRest))
    (readOldValue : OldPtr st.data.next readValue) (readAllocation : st.data.next+1≤ceiling.heap)
    (readSource : NamedReadCost metadata (AssemblyLisp.alloc st readValue (.atom 0)) (.cell st.data.next) readValue environment
      readOut readResult headEvents readCost before names)
    (readHeapBound : readOut.data.next≤ceiling.heap) (readAtomBound : names.finish≤ceiling.atoms)
    (below : ∀ symbol p q,st.atomicFields symbol=some (p,q) → symbol+3<before.finish)
    (collection : HeapCollectCost st.data.next readOut.data.heap readOut.data.next readResult heap next headValue gcCost)
    (peak : readOut.data.next+(next-st.data.next)≤ceiling.heap)
    (actual : AssemblyLisp.EvalState) (sigma : Nat → Nat) (fuel : Nat) (steps pending hits : I32)
    (s : StoreRecord) (m : Memory) (caller : Frame) (w : HostWorld) (dynamic : List (Nat × List X86.Byte))
    (paired : PairedEvaluationState st actual sigma before)
    (inputs : RawRecordExactEvaluationInputs env bounds actual headEvents (1+(1+4+(readCost+1)+gcCost)+6) ceiling before
      fuel steps pending hits s caller m w dynamic)
    (enough : 1+(1+4+(readCost+1)+gcCost)+6+headCost+3+(printed.length+3)≤fuel)
    (outputRoom : w.output.length+(headEvents.filterMap biosOutput).length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length+
      (if event then 1 else 0)≤262144)
    (eventRoom : w.events.length+headEvents.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+headRequests.length+1+
      (AssemblyPrinter.nameRequests browserPrintContext printed).length≤524288)
    (full : if event then 524288≤w.events.length+headEvents.length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length
      else 262144≤w.output.length+(headEvents.filterMap biosOutput).length+(AssemblyPrinter.characterRequests browserPrintContext 40).length+
        headRequests.length+1+(AssemblyPrinter.nameRequests browserPrintContext printed).length) :
    PairedEvlisTailPrintHostFaultResult env bounds b printer st (AssemblyLisp.collect readOut heap next) (AssemblyLisp.alloc (AssemblyLisp.collect readOut heap next) (.cell valueIndex) (.atom 0))
      sigma names parentArguments environment headValue headEvents (1+4+(readCost+1)+gcCost) headRequests headCost printed byte event
      false fuel ceiling steps s caller m w := by
  have frontier : st.data.next≤(AssemblyLisp.collect readOut heap next).data.next := by
    cases collection <;> simp [AssemblyLisp.collect]
  have headTrace:=named_eval_source_trace
    (original_read_quote_named_source metadata before names st readOut readArguments environment readQuoted readValue readRest
      readResult headValue readQuoteIndex readIndex heap next headEvents readCost gcCost readNode readDifferent readFound
      readQuote readSelected readSource collection)
  have headIH:=paired_precise_eval_original_read_quote_correct env bounds b profile maximum address binding closure
    metadata effects before names st readOut readArguments environment readQuoted readValue readRest readResult headValue
    readQuoteIndex readIndex heap next headEvents readCost gcCost ceiling valid readNode readDifferent readFound readQuote readSelected
    oldEnvironment readOldValue readAllocation readSource readHeapBound readAtomBound below collection peak
  exact paired_precise_evlis_completed_head_print_cons_tail_host_limit_failure env bounds b printer bindings before names effects st (AssemblyLisp.collect readOut heap next)
    index arguments environment quoted rest head quoteIndex valueIndex tailIndex offset cellTail cellFound tailFound ceiling node different found quote selected
    oldEnvironment oldValue allocationBound middle headRequests headCost headSource printed byte tailName spelling event
    outerArguments savedTail outerDifferent outerFound parentArguments (.cell readIndex) headValue headEvents
    (1+4+(readCost+1)+gcCost) parentDifferent parentFound oldTail frontier headTrace headIH
    actual sigma fuel steps pending hits s m caller w dynamic paired inputs enough outputRoom eventRoom full

end SectorLisp.WasmBridge.RawGcBoundary
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_eval_original_read_quote_correct
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_original_read_quote_head_print_dotted_tail_host_limit_failure
#print axioms SectorLisp.WasmBridge.RawGcBoundary.paired_precise_evlis_original_read_quote_head_print_cons_tail_host_limit_failure
