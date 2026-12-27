import SectorLispWasm.RepairedRawCallHeapFrame
import SectorLispWasm.RepairedRawConcreteAnnotation

namespace SectorLisp.WasmBridge.RawConcrete
open AssemblyConcrete RepairedReader

/-- Actual finite carried-source Eval derives its exact heap prefix frame
    without a named-cost, certificate, closure or machine-run premise. -/
theorem eval_source_old_agree {st out : RuntimeEvalState} {expression environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : Eval browserReaderContext browserPrintContext st expression environment out result events) :
    OldAgree st.eval.data.heap out.eval.data.heap st.eval.data.next := by
  obtain ⟨cost,named⟩:=eval_annotation source
  exact raw_record_named_eval_old_agree named

/-- Actual finite carried-source Evlis derives its exact heap prefix frame
    without a named-cost, certificate, closure or machine-run premise. -/
theorem evlis_source_old_agree {st out : RuntimeEvalState} {arguments environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : Evlis browserReaderContext browserPrintContext st arguments environment out result events) :
    OldAgree st.eval.data.heap out.eval.data.heap st.eval.data.next := by
  obtain ⟨cost,named⟩:=evlis_annotation source
  exact raw_record_named_evlis_old_agree named

/-- Actual finite carried-source Evcon derives its exact heap prefix frame
    without a named-cost, certificate, closure or machine-run premise. -/
theorem evcon_source_old_agree {st out : RuntimeEvalState} {clauses environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : Evcon browserReaderContext browserPrintContext st clauses environment out result events) :
    OldAgree st.eval.data.heap out.eval.data.heap st.eval.data.next := by
  obtain ⟨cost,named⟩:=evcon_annotation source
  exact raw_record_named_evcon_old_agree named

/-- Actual finite carried-source Apply derives its exact heap prefix frame
    without a named-cost, certificate, closure or machine-run premise. -/
theorem apply_source_old_agree {st out : RuntimeEvalState} {function arguments environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : Apply browserReaderContext browserPrintContext st function arguments environment out result events) :
    OldAgree st.eval.data.heap out.eval.data.heap st.eval.data.next := by
  obtain ⟨cost,named⟩:=apply_annotation source
  exact raw_record_named_apply_old_agree named

/-- If closure has been established at application entry, its two actual
    recursive source calls retain that same closed prefix up to the outer GC.
    This discharges the outer GC duty from the entry duty; it does not claim
    arbitrary raw decoder states or all recursive entries are closed. -/
theorem application_source_collection_closed {st st1 st2 : RuntimeEvalState}
    {arguments environment values function result : Ptr} {firstEvents secondEvents : List X86.BiosEvent}
    (head : Evlis browserReaderContext browserPrintContext st arguments environment st1 values firstEvents)
    (tail : Apply browserReaderContext browserPrintContext st1 function values environment st2 result secondEvents)
    (closed : OldClosed st.eval.data.heap st.eval.data.next) :
    OldClosed st2.eval.data.heap st.eval.data.next := by
  obtain ⟨firstCost,headNamed⟩:=evlis_annotation head
  have frame:=raw_old_agree_trans (evlis_source_old_agree head) (apply_source_old_agree tail)
    (raw_record_named_evlis_heap_growth headNamed).1
  exact raw_old_closed_transport closed frame

end SectorLisp.WasmBridge.RawConcrete
#print axioms SectorLisp.WasmBridge.RawConcrete.eval_source_old_agree
#print axioms SectorLisp.WasmBridge.RawConcrete.evlis_source_old_agree
#print axioms SectorLisp.WasmBridge.RawConcrete.evcon_source_old_agree
#print axioms SectorLisp.WasmBridge.RawConcrete.apply_source_old_agree
#print axioms SectorLisp.WasmBridge.RawConcrete.application_source_collection_closed
