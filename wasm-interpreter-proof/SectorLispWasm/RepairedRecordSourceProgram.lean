import SectorLispWasm.RepairedRecordSourceCertificates
import SectorLispWasm.RepairedRecordParsedProgram
import SectorLispWasm.RepairedRecordSourceObservations

namespace SectorLisp.WasmBridge.RecordConcrete
open Wasm SlispCompiler.Wasm RepairedReader RepairedReader.SourceHeap

/-- The actual initialized READ31, host boundary and all18 Eval22 program
construct both exported calls and the complete common state/ordered I/O
result, with no NamedCost/source-certificate/heap-width/post-state/run premise.
Exact carried source semantics and finite entry/atom/word/host capacities
remain explicit. Raw-field/failure and arbitrary older witnesses stay open. -/
theorem source_program (options : BrowserWarmup.Options) (maxToken : Nat) (fits : maxToken<32768)
    (world : X86.BiosWorld) {parsed : AssemblyReader.ReaderState} {root : Ptr}
    {readEvents : List X86.BiosEvent}
    (read : AssemblyReader.ReadFields browserReaderContext
      (readRawState (AssemblyReader.refreshFields (InitialSource.reader world))) parsed root readEvents)
    (replacement : Option (List X86.BiosKey)) {out : AssemblyConcrete.RuntimeEvalState}
    {result : Ptr} {events : List X86.BiosEvent}
    (source : SectorLisp.WasmBridge.RecordConcrete.Eval browserReaderContext browserPrintContext
      ⟨ParseBoundary.source parsed.eval replacement,parsed.records,parsed.finish⟩ root (.atom 0) out result events) :
    ∃ readCost evalCost,
      ReadFieldsCost browserReaderContext (readRawState (AssemblyReader.refreshFields (InitialSource.reader world)))
        parsed root readEvents readCost ∧
      RecordNamedEvalCost carriedMetadata (ParseBoundary.source parsed.eval replacement) root (.atom 0) out.eval result events
        evalCost (.ofReader parsed) (names out) ∧
      SourceTraceEffects (readRawState (AssemblyReader.refreshFields (InitialSource.reader world))).eval
        parsed.eval readEvents ∧
      SourceTraceEffects (ParseBoundary.source parsed.eval replacement) out.eval events ∧
      ∀ ceiling : EvaluationCeiling, parsed.eval.data.next+evalCost ≤ ceiling.heap →
        (names out).finish ≤ ceiling.atoms → ceiling.atoms ≤ 32768 → SourceWordCeilingFits ceiling →
        RecordParsedProgram.Conditions options maxToken world parsed readCost replacement events evalCost ceiling →
        ∀ (b : HostBindings) (caller : Frame), caller.inst=RepairedInitialization.inst →
        AssemblyLisp.Eval (recordPrimitiveEffects carriedMetadata) (ParseBoundary.source parsed.eval replacement)
          root (.atom 0) out.eval result events ∧
        RecordParsedProgram.Execution options maxToken fits b world parsed root readEvents readCost replacement
          out.eval (names out) result events evalCost ceiling caller := by
  obtain ⟨readCost,readCosted⟩ := read_fields_cost_exists read
  obtain ⟨evalCost,named,certificate⟩ := eval_source_certificate_exists source
  refine ⟨readCost,evalCost,readCosted,named,read_fields_source_trace read,eval_source_trace source,?_⟩
  intro ceiling budget atoms space words conditions b caller instanceEq
  obtain ⟨added,records,frontier⟩ := record_named_eval_cost_extension named
  have parsedLimit : parsed.finish ≤ 32768 := by
    change parsed.finish ≤ (names out).finish at frontier
    omega
  have empty : HeapAtomWidths (readRawState (AssemblyReader.refreshFields (InitialSource.reader world))).eval.data.heap := by
    intro index p q found;cases found
  have offsets : RecordOffsetsBelow (readRawState (AssemblyReader.refreshFields (InitialSource.reader world))).records
      (readRawState (AssemblyReader.refreshFields (InitialSource.reader world))).finish := by
    simpa only [readRawState,AssemblyReader.refreshFields] using initial_record_offsets world
  obtain ⟨nameOffsets,heapWidths,rootWidth,fields⟩ := read_fields_atom_widths browserReaderContext read offsets empty parsedLimit
  obtain ⟨raw,rawRead,eq⟩ := read
  have valid : HeapInvariant parsed.eval.data.heap parsed.eval.data.next := by
    rw [eq]
    exact (read_invariant browserReaderContext rawRead empty_heapInvariant).1
  have atomic : AtomicAtoms parsed.eval := by rw [eq];exact record_atomic_atoms raw
  have initial : SourceCertificateStart (ParseBoundary.source parsed.eval replacement) (.ofReader parsed) (.atom 0) :=
    ⟨valid,atomic,nameOffsets,heapWidths,fields,True.intro,by change 0<32768;decide⟩
  have certified := certificate ceiling initial rootWidth budget atoms space words
  exact (RecordParsedProgram.certified_program options maxToken fits world readCosted replacement carriedMetadata
    ceiling certified conditions b caller instanceEq).2

end SectorLisp.WasmBridge.RecordConcrete
#print axioms SectorLisp.WasmBridge.RecordConcrete.source_program
