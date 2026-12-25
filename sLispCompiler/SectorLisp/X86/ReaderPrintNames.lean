import SectorLisp.AssemblyReadNames
import SectorLisp.X86.AssemblyReaderRep
import SectorLisp.X86.PrintMachineResources

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- PRINT uses the reader's actual ordered offset-labelled records. -/
def readerPrintNames (reader : AssemblyReader.ReaderState) : SymbolNames :=
  fun offset => lookupInitialOffset offset reader.records

/-- Appending interned names retains each previous first offset lookup. -/
theorem lookup_initial_offset_append_preserves {offset : Nat} {name : List Byte}
    {records : List (Nat × List Byte)} (found : lookupInitialOffset offset records=some name)
    (added : List (Nat × List Byte)) : lookupInitialOffset offset (records++added)=some name := by
  revert found
  induction records with
  | nil =>
    intro found
    simp [lookupInitialOffset] at found
  | cons entry rest ih =>
    intro found
    rcases entry with ⟨candidate,bytes⟩
    by_cases same : candidate=offset
    · simpa only [List.cons_append,lookupInitialOffset,if_pos same] using found
    · have later : lookupInitialOffset offset rest=some name := by
        simpa only [lookupInitialOffset,if_neg same] using found
      simpa only [List.cons_append,lookupInitialOffset,if_neg same] using ih later

/-- Every finite READ retains previously available PRINT spellings,
including duplicate spellings with their distinct assembly offsets. -/
theorem read_print_names_preserved {context : AssemblyReader.ReaderContext}
    {reader output : AssemblyReader.ReaderState} {value : Ptr} {events : List BiosEvent}
    (run : AssemblyReader.Read context reader output value events)
    {offset : Nat} {name : List Byte} (found : readerPrintNames reader offset=some name) :
    readerPrintNames output offset=some name := by
  obtain ⟨added,records⟩ := (AssemblyReader.read_name_frame run).2
  change lookupInitialOffset offset output.records=some name
  rw [records]
  exact lookup_initial_offset_append_preserves found added

/-- The returned reader representation supplies every PRINT name and
terminating NUL. A subsequent actual routine needs only its explicit stack
budget and separation from the updated table frontier; it does not assume
an independently fabricated name map or child printer resources. -/
theorem reader_rep_print_resources {reader : AssemblyReader.ReaderState} {before : State}
    {world : BiosWorld} {reserve : Nat} (rep : AssemblyReaderRep reader before world)
    (code : RuntimeCodeLoaded before) (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0) (direction : before.flags.direction=false)
    (bx : before.regs .bx=2) (lower : 512+reserve≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+1<32768)
    (separate : reader.finish≤(before.regs .sp).toNat-reserve) :
    PrintMachineResources ⟨0,2⟩ reader.eval (readerPrintNames reader) reserve before := by
  have contextRep : PrintContextRep ⟨0,2⟩ before := by
    constructor <;> simp [readByteReg,byteRegWord,byteRegHigh,bx]
  refine ⟨code,rep.evaluation.heap,cs,ss,direction,bx,contextRep,lower,upper,?_⟩
  intro offset name found
  have table := symbol_scan_to_table rep.symbols offset name found
  exact ⟨table.2,by have bound := table.1; omega⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.lookup_initial_offset_append_preserves
#print axioms SectorLisp.X86.read_print_names_preserved
#print axioms SectorLisp.X86.reader_rep_print_resources
