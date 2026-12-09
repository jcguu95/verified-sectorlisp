import SectorLisp.X86.AssemblyReaderRep
import SectorLisp.X86.AdmittedTraceCutKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedReaderWorldCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/-- Forward projection keeps the actual count, states, worlds and events.
It is applied only after the admitted prefix has been constructed. -/
theorem admitted_prefix_actual_bios {Protected : Address → Prop} {halt : State → Prop}
    {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (run : AdmittedBiosPrefix Protected halt count before out world after events) :
    BiosExecution count before out world after events := by
  induction run with
  | zero st world => exact .zero st world
  | cpu active step frame tail ih => exact .cpu step ih
  | service active call tail ih => exact .service (admitted_call_erases call) ih

/-- The machine execution starts at the original caller. The full token post
keeps its distinct actual called-state anchor; neither SP anchor is rewritten. -/
theorem assembly_reader_scan_return_original_world_rep
    {context : AssemblyReader.ReaderContext} {reader : AssemblyReader.ReaderState}
    {before called stopped out : State} {world after : BiosWorld}
    {scratch count : Nat} {result : TokenScanResult} {events : List BiosEvent}
    (initial : AssemblyReaderRep reader before world)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    (post : GetTokenScanReturnPost reader.eval called stopped out after scratch
      reader.records reader.finish result)
    (machine : BiosExecution count before out world after events)
    (trace : events=AssemblyReader.scanEvents context reader result) :
    AssemblyReaderRep (AssemblyReader.scanState context reader result) out after := by
  have replay : observeBiosEvents world events=
      some (AssemblyReader.scanState context reader result).eval.world := by
    rw [trace,←initial.environment]
    exact AssemblyReader.scan_state_observed observed
  have worldSame : after=(AssemblyReader.scanState context reader result).eval.world :=
    Option.some.inj ((bios_execution_observed machine).symm.trans replay)
  exact ⟨⟨post.representation.heap,post.representation.atomic,post.representation.cache⟩,
    post.symbols,post.pending,worldSame.symm⟩

end SectorLisp.X86.FirmwareAdmittedReaderWorldCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedReaderWorldCurrentDraft.admitted_prefix_actual_bios
#print axioms SectorLisp.X86.FirmwareAdmittedReaderWorldCurrentDraft.assembly_reader_scan_return_original_world_rep
