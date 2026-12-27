import SectorLispWasm.RepairedRawSourceCertificates
import SectorLispWasm.RepairedRawParsedProgram
import SectorLispWasm.RepairedRawFieldCoherence

namespace SectorLisp.WasmBridge.RawConcrete
open Wasm SlispCompiler.Wasm RepairedReader RepairedReader.SourceHeap

/-- The actual initialized READ31, host boundary and all18 Eval22 program
construct both exported calls and the complete common state/ordered I/O
result, with no NamedCost/source-certificate/heap-liveness/post-state/run premise.
Exact carried source semantics and finite entry/atom/word/host capacities
remain explicit. The raw carried source retains finite executable car-first GC and decoded PRINT AX. Arbitrary older metadata, original PRINT aliases, mixed-order correspondence and full failure integration remain open. -/
theorem source_program (options : BrowserWarmup.Options) (maxToken : Nat) (fits : maxToken<32768)
    (world : X86.BiosWorld) {parsed : AssemblyReader.ReaderState} {root : Ptr}
    {readEvents : List X86.BiosEvent}
    (read : ReadRawFields browserReaderContext
      (readRawState (refreshRawFields (InitialSource.reader world))) parsed root readEvents)
    (replacement : Option (List X86.BiosKey)) {out : AssemblyConcrete.RuntimeEvalState}
    {result : Ptr} {events : List X86.BiosEvent}
    (source : SectorLisp.WasmBridge.RawConcrete.Eval browserReaderContext browserPrintContext
      ⟨ParseBoundary.source parsed.eval replacement,parsed.records,parsed.finish⟩ root (.atom 0) out result events) :
    ∃ readCost evalCost,
      ReadRawFieldsCost browserReaderContext (readRawState (refreshRawFields (InitialSource.reader world)))
        parsed root readEvents readCost ∧
      RawRecordNamedEvalCost carriedMetadata (ParseBoundary.source parsed.eval replacement) root (.atom 0) out.eval result events
        evalCost (.ofReader parsed) (names out) ∧
      ∀ ceiling : EvaluationCeiling, parsed.eval.data.next+evalCost ≤ ceiling.heap →
        (names out).finish ≤ ceiling.atoms → ceiling.atoms ≤ 32768 → SourceWordCeilingFits ceiling →
        RawParsedProgram.Conditions options maxToken world parsed readCost replacement events evalCost ceiling →
        ∀ (b : HostBindings) (caller : Frame), caller.inst=RepairedInitialization.inst →
        AssemblyLisp.Eval (rawPrimitiveEffects carriedMetadata) (ParseBoundary.source parsed.eval replacement)
          root (.atom 0) out.eval result events ∧
        RawParsedProgram.Execution options maxToken fits b world parsed root readEvents readCost replacement
          out.eval (names out) result events evalCost ceiling caller := by
  obtain ⟨readCost,readCosted⟩ := read_raw_fields_cost_exists read
  obtain ⟨evalCost,named,certificate⟩ := eval_source_certificate_exists source
  refine ⟨readCost,evalCost,readCosted,named,?_⟩
  intro ceiling budget atoms space words conditions b caller instanceEq
  obtain ⟨added,records,frontier⟩ := raw_record_named_eval_cost_extension named
  have parsedLimit : parsed.finish ≤ 32768 := by
    change parsed.finish ≤ (names out).finish at frontier
    omega
  have empty : HeapAtomWidths (readRawState (refreshRawFields (InitialSource.reader world))).eval.data.heap := by
    intro index p q found;cases found
  have offsets : RecordOffsetsBelow (readRawState (refreshRawFields (InitialSource.reader world))).records
      (readRawState (refreshRawFields (InitialSource.reader world))).finish := by
    simpa only [readRawState,refreshRawFields] using initial_record_offsets world
  obtain ⟨nameOffsets,heapWidths,rootWidth,fields⟩ := read_raw_fields_atom_widths browserReaderContext read offsets empty parsedLimit
  have initial : SourceCertificateStart (ParseBoundary.source parsed.eval replacement) (.ofReader parsed) (.atom 0) :=
    ⟨nameOffsets,heapWidths,fields,by change 0<32768;decide,by change 0<32768;decide⟩
  have certified := certificate ceiling initial rootWidth budget atoms space words
  exact (RawParsedProgram.certified_program options maxToken fits world readCosted replacement carriedMetadata
    ceiling certified conditions b caller instanceEq).2

end SectorLisp.WasmBridge.RawConcrete
#print axioms SectorLisp.WasmBridge.RawConcrete.source_program
