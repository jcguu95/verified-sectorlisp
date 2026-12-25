import SectorLispWasm.RepairedRecordSourceCertificates
import SectorLispWasm.RepairedRecordCertifiedMutualSimulation

namespace SectorLisp.WasmBridge.RecordConcrete
open Wasm SlispCompiler.Wasm RepairedReader RepairedReader.SourceHeap

/-- Every finite all18 typed carried-source Eval gives the complete actual
WASM caller execution and common runtime/memory/records/ordered-I-O result.
Initial source invariants and one finite entry/atom/word budget remain explicit;
no named cost, source certificate, child run or future machine state is an input.
This does not establish raw-field/failure or arbitrary older witness completeness. -/
theorem source_eval_simulation
    (env : RepairedReader.CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (profile : RepairedReader.EvaluatorCopyProfile env.toEvaluatorRuntime) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (collectorAddress : Nat) (collectorBinding : profile.runtime.inst.funcs[16]?=some collectorAddress)
    (collectorClosure : profile.runtime.funcs[collectorAddress]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (printer : ListRuntime) (printerBindings : RepairedReader.EvaluatorPrintBindings env.toEvaluatorRuntime printer)
    {st out : AssemblyConcrete.RuntimeEvalState} {expression environment result : Ptr}
    {events : List X86.BiosEvent}
    (source : Eval browserReaderContext browserPrintContext st expression environment out result events) :
    ∃ cost, RecordNamedEvalCost carriedMetadata st.eval expression environment out.eval result events cost (names st) (names out) ∧
      ∀ ceiling : EvaluationCeiling, SourceCertificateStart st.eval (names st) environment → AtomWidth expression →
        st.eval.data.next+cost ≤ ceiling.heap → (names out).finish ≤ ceiling.atoms → ceiling.atoms ≤ 32768 →
        SourceWordCeilingFits ceiling →
        RecordEvaluationSimulation env.toEvaluatorRuntime bounds b st.eval out.eval (names st) (names out) result events cost
          ceiling (evaluationCall 22 expression environment) := by
  obtain ⟨cost,named,certificate⟩ := eval_source_certificate_exists source
  refine ⟨cost,named,?_⟩
  intro ceiling initial width budget atoms space words
  exact RepairedReader.record_certified_eval_simulation env bounds b carriedMetadata ceiling profile maximum collectorAddress collectorBinding collectorClosure printer printerBindings (certificate ceiling initial width budget atoms space words)

/-- Initialized corrected READ and every all18 typed carried-source Eval
construct the complete actual native Eval22 simulation. Initial heap, widths,
name invariants, source cost/certificate and result/machine execution are all
derived. Only the source program and finite global entry/atom/word budget
remain explicit, alongside the actual runtime/host contract quantified by
RecordEvaluationSimulation. The full raw-field/failure scope stays open. -/
theorem parsed_source_eval_simulation
    (env : RepairedReader.CurrentEvaluatorRuntime) (bounds : ScanBounds) (b : HostBindings)
    (profile : RepairedReader.EvaluatorCopyProfile env.toEvaluatorRuntime) (maximum : profile.runtime.maxPages=bounds.maxPages)
    (collectorAddress : Nat) (collectorBinding : profile.runtime.inst.funcs[16]?=some collectorAddress)
    (collectorClosure : profile.runtime.funcs[collectorAddress]?=some
      (.funcNative profile.runtime.inst (.tf [.i32,.i32] [.i32]) [.i32,.i32,.i32,.i32,.i32,.i32] CollectBody.body))
    (printer : ListRuntime) (printerBindings : RepairedReader.EvaluatorPrintBindings env.toEvaluatorRuntime printer)
    (world : X86.BiosWorld) {parsed : AssemblyReader.ReaderState} {out : AssemblyConcrete.RuntimeEvalState}
    {expression result : Ptr} {readEvents evalEvents : List X86.BiosEvent}
    (read : AssemblyReader.ReadFields browserReaderContext (InitialSource.reader world) parsed expression readEvents)
    (source : Eval browserReaderContext browserPrintContext (AssemblyConcrete.readerOutput parsed) expression (.atom 0) out result evalEvents) :
    ∃ cost, RecordNamedEvalCost carriedMetadata parsed.eval expression (.atom 0) out.eval result evalEvents cost
      (SourceNames.ofReader parsed) (names out) ∧
      ∀ ceiling : EvaluationCeiling, parsed.eval.data.next+cost ≤ ceiling.heap →
        (names out).finish ≤ ceiling.atoms → ceiling.atoms ≤ 32768 → SourceWordCeilingFits ceiling →
        RecordEvaluationSimulation env.toEvaluatorRuntime bounds b parsed.eval out.eval (SourceNames.ofReader parsed) (names out)
          result evalEvents cost ceiling (evaluationCall 22 expression (.atom 0)) := by
  obtain ⟨cost,named,correct⟩ := source_eval_simulation env bounds b profile maximum collectorAddress collectorBinding
    collectorClosure printer printerBindings source
  refine ⟨cost,named,?_⟩
  intro ceiling budget atoms space words
  obtain ⟨added,records,frontier⟩ := record_named_eval_cost_extension named
  have parsedLimit : parsed.finish ≤ 32768 := by
    change parsed.finish ≤ (names out).finish at frontier
    omega
  obtain ⟨initial,width⟩ := parsed_source_certificate_start world read parsedLimit
  exact correct ceiling initial width budget atoms space words

end SectorLisp.WasmBridge.RecordConcrete
#print axioms SectorLisp.WasmBridge.RecordConcrete.source_eval_simulation
#print axioms SectorLisp.WasmBridge.RecordConcrete.parsed_source_eval_simulation
