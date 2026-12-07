import SectorLisp.X86.ReaderMachineEnvironment
import SectorLisp.X86.GetObjectReaderWholePrefix

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The READ constructor's actual scanner prefix in the uniform mutual-proof
interface. Fixed BX determines the semantic page/color at this real entry and
at its prepared185 continuation. Whole resources and spare RAM are derived
for that same prefix; the firmware family supplies only the scanner's ABI. -/
theorem read_machine_whole_prefix {reader output : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult} {value : Ptr}
    {events : List BiosEvent} {budget objectBudget limit : Nat}
    (environment : ReaderFirmwareEnvironment)
    (certificate : AssemblyReader.ReadStack readerMachineContext reader output value events budget)
    (whole : AssemblyReader.ReaderWholeResources reader output (before.regs .sp).toNat budget limit)
    (spare : ReaderSpareBytes before reader.finish limit) (smaller : objectBudget≤budget)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    (pre : ReaderMachineEntry reader before world 182) :
    ∃ (count : Nat) (middle : State) (after : BiosWorld), ArchitectureCore.Steps count before middle ∧
      BiosExecution count before middle world after (AssemblyReader.scanEvents readerMachineContext reader result) ∧
      GetObjectReaderPrefixPost reader before middle after result ∧
      ReaderObjectMachineEntry (AssemblyReader.scanState readerMachineContext reader result) middle after result.token ∧
      AssemblyReader.ReaderWholeResources (AssemblyReader.scanState readerMachineContext reader result)
        output (middle.regs .sp).toNat objectBudget limit ∧
      ReaderSpareBytes middle (AssemblyReader.scanState readerMachineContext reader result).finish limit := by
  have context := (reader_machine_entry_context pre).1
  have zero := (reader_machine_entry_context pre).2
  have actualCertificate : AssemblyReader.ReadStack (tokenReaderContext before) reader output value events budget := by
    rw [context]
    exact certificate
  obtain ⟨count,middle,after,steps,bios,prepared,continuation,preserved,sourceRoom⟩ :=
    get_object_reader_whole_prefix actualCertificate whole spare smaller observed
      (environment.supply reader) (environment.assumptions reader) pre.representation pre.code pre.entry
      pre.forward pre.cs pre.es pre.ss zero
  have machine : ReaderMachineEntry (AssemblyReader.scanState readerMachineContext reader result) middle after 185 :=
    ⟨by simpa only [context] using prepared.representation,prepared.code,prepared.entry,
      prepared.direction.trans pre.forward,(congrFun prepared.segments .cs).trans pre.cs,
      (congrFun prepared.segments .es).trans pre.es,(congrFun prepared.segments .ss).trans pre.ss,
      prepared.bx.trans pre.bx⟩
  have objectEntry : ReaderObjectMachineEntry (AssemblyReader.scanState readerMachineContext reader result)
      middle after result.token :=
    ⟨machine,prepared.token,prepared.destination,prepared.classification,by simpa only [context] using sourceRoom⟩
  exact ⟨count,middle,after,steps,by simpa only [context] using bios,prepared,objectEntry,
    by simpa only [context] using continuation,by simpa only [context] using preserved⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.read_machine_whole_prefix
