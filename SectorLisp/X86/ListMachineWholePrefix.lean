import SectorLisp.X86.ReaderMachineEnvironment
import SectorLisp.X86.GetListReaderSpareBudgetPrefix
import SectorLisp.AssemblyReaderNameSpace

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Uniform actual GetList288 scanner/dispatch prefix. The computed closing
byte chooses371 or295. The same run supplies exact events, prepared token
facts, full continuation resources and original spare RAM under the fixed BX
context; no post-scan memory or recursive list/head run is an input. -/
theorem list_machine_whole_prefix {reader output : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult} {value : Ptr}
    {events : List BiosEvent} {budget limit : Nat}
    (environment : ReaderFirmwareEnvironment)
    (certificate : AssemblyReader.ListStack readerMachineContext reader output value events budget)
    (whole : AssemblyReader.ReaderWholeResources reader output (before.regs .sp).toNat budget limit)
    (spare : ReaderSpareBytes before reader.finish limit)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    (pre : ReaderMachineEntry reader before world 288) :
    ∃ (count : Nat) (middle : State) (after : BiosWorld), ArchitectureCore.Steps count before middle ∧
      BiosExecution count before middle world after (AssemblyReader.scanEvents readerMachineContext reader result) ∧
      GetListReaderPrefixPost reader before middle after result ∧
      ReaderMachineEntry (AssemblyReader.scanState readerMachineContext reader result) middle after
        (if result.token=[41] then 371 else 295) ∧
      AssemblyReader.ReaderWholeResources (AssemblyReader.scanState readerMachineContext reader result)
        output (middle.regs .sp).toNat budget limit ∧
      ReaderSpareBytes middle (AssemblyReader.scanState readerMachineContext reader result).finish limit ∧
      (readByteReg middle .al=40 ↔ result.token=[40]) ∧
      (middle.regs .di).toNat=32768+4*reader.eval.data.next+result.token.length ∧
      32768+4*(AssemblyReader.scanState readerMachineContext reader result).eval.data.next+
        result.token.length+1<65536 := by
  have context := (reader_machine_entry_context pre).1
  have zero := (reader_machine_entry_context pre).2
  have actualCertificate : AssemblyReader.ListStack (tokenReaderContext before) reader output value events budget := by
    rw [context]
    exact certificate
  obtain ⟨count,middle,after,steps,bios,prepared,classification,destination,nonempty,preserved,resources,sourceRoom⟩ :=
    get_list_reader_spare_budget_prefix actualCertificate whole.resources spare whole.names.limitFloor observed
      (environment.supply reader) (environment.assumptions reader) pre.representation pre.code pre.entry
      pre.forward pre.cs pre.es pre.ss zero
  have machine : ReaderMachineEntry (AssemblyReader.scanState readerMachineContext reader result) middle after
      (if result.token=[41] then 371 else 295) :=
    ⟨by simpa only [context] using prepared.representation,prepared.code,prepared.entry,
      prepared.direction.trans pre.forward,(congrFun prepared.segments .cs).trans pre.cs,
      (congrFun prepared.segments .es).trans pre.es,(congrFun prepared.segments .ss).trans pre.ss,
      prepared.bx.trans pre.bx⟩
  have continuation := AssemblyReader.reader_whole_resources_scan (context := readerMachineContext)
    observed whole (Nat.le_refl budget)
  have actualWhole : AssemblyReader.ReaderWholeResources (AssemblyReader.scanState readerMachineContext reader result)
      output (middle.regs .sp).toNat budget limit := by
    simpa only [prepared.stack] using continuation
  exact ⟨count,middle,after,steps,by simpa only [context] using bios,prepared,machine,actualWhole,
    by simpa only [context] using preserved,classification,destination,by simpa only [context] using sourceRoom⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.list_machine_whole_prefix
