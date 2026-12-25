import SectorLispWasm.RepairedRecordConcreteSource
import SectorLispWasm.SourceTraceEffects

namespace SectorLisp.WasmBridge.RecordConcrete
open AssemblyConcrete

/-- Canonicalizing the actual AX word preserves the original PRINT relation,
including recursive printing, the returned word, live pointer, state and events.
The validity needed here is derived from PRINT itself, not an extra premise. -/
theorem PrintEffect.original {context : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : PrintEffect context st arguments first environment out result events) :
    AssemblyConcrete.PrintEffect context st arguments first environment out result events := by
  cases source with
  | realized printed =>
    obtain ⟨registers,requests,execution,returned,valid,state,eventEq⟩ := printed
    obtain ⟨fits,live,same⟩ := RepairedReader.decode_print_pointer valid
    exact .realized ⟨registers,requests,execution,returned.trans same.symm,live,state,eventEq⟩

/-- Refreshing the READ field view changes neither original parsing nor its
heap, cache, name records, frontier, pending byte, result and ordered I/O.
This statement deliberately retains the field difference rather than claiming
equivalence to an evaluator whose atom fields stay frozen after READ. -/
theorem ReadEffect.original_frame {context : AssemblyReader.ReaderContext}
    {st out : RuntimeEvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : ReadEffect context st arguments first environment out result events) :
    ∃ (rest : Ptr) (parsed : AssemblyReader.ReaderState),
      AssemblyLisp.fetch st.eval arguments = some (first,rest) ∧
      AssemblyReader.Read context (readerInput st) parsed result events ∧
      out = readerOutput (AssemblyReader.refreshFields parsed) := by
  cases source with
  | realized found read =>
    obtain ⟨parsed,original,state⟩ := read
    exact ⟨_,parsed,found,original,congrArg readerOutput state⟩

/-- The updated READ boundary consumes exactly the recorded keyboard prefix
and appends exactly its recorded teletype requests. No execution or fuel
assumption is needed for this source-level observation. -/
theorem read_fields_source_trace {st out : AssemblyReader.ReaderState}
    {result : Ptr} {events : List X86.BiosEvent}
    (source : AssemblyReader.ReadFields browserReaderContext st out result events) :
    SourceTraceEffects st.eval out.eval events := by
  obtain ⟨parsed,original,rfl⟩ := source
  simpa only [SourceTraceEffects,AssemblyReader.refreshFields] using read_source_trace original

theorem ReadEffect.source_trace {st out : RuntimeEvalState}
    {arguments first environment result : Ptr} {events : List X86.BiosEvent}
    (source : ReadEffect browserReaderContext st arguments first environment out result events) :
    SourceTraceEffects st.eval out.eval events := by
  cases source with
  | realized found read =>
    obtain ⟨parsed,original,rfl⟩ := read
    exact read_source_trace original

/-- The canonical PRINT result retains the original output and input queue. -/
theorem PrintEffect.source_trace {context : AssemblyPrinter.PrintContext}
    {st out : RuntimeEvalState} {arguments first environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : PrintEffect context st arguments first environment out result events) :
    SourceTraceEffects st.eval out.eval events := by
  cases source.original with
  | realized printed => exact print_source_trace printed

/-- Exact input consumption and output requests follow through all 18 rules
directly from the carried-state source derivation. No cost annotation, chosen
metadata projection, future execution or resource premise is supplied. -/
theorem eval_source_trace {st out : RuntimeEvalState} {expression environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : Eval browserReaderContext browserPrintContext st expression environment out result events) :
    SourceTraceEffects st.eval out.eval events := by
  refine Eval.rec
    (motive_1 := fun st _ _ out _ events _ => SourceTraceEffects st.eval out.eval events)
    (motive_2 := fun st _ _ out _ events _ => SourceTraceEffects st.eval out.eval events)
    (motive_3 := fun st _ _ out _ events _ => SourceTraceEffects st.eval out.eval events)
    (motive_4 := fun st _ _ _ out _ events _ => SourceTraceEffects st.eval out.eval events)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source
  all_goals intros
  all_goals solve
    | assumption
    | exact SourceWorldEffects.refl _
    | apply SourceWorldEffects.trans <;> assumption
    | apply ReadEffect.source_trace <;> assumption
    | apply PrintEffect.source_trace <;> assumption

end SectorLisp.WasmBridge.RecordConcrete

#print axioms SectorLisp.WasmBridge.RecordConcrete.PrintEffect.original
#print axioms SectorLisp.WasmBridge.RecordConcrete.ReadEffect.original_frame
#print axioms SectorLisp.WasmBridge.RecordConcrete.read_fields_source_trace
#print axioms SectorLisp.WasmBridge.RecordConcrete.ReadEffect.source_trace
#print axioms SectorLisp.WasmBridge.RecordConcrete.PrintEffect.source_trace
#print axioms SectorLisp.WasmBridge.RecordConcrete.eval_source_trace
