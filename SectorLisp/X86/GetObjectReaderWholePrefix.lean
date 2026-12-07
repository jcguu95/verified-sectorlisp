import SectorLisp.X86.GetObjectReaderSparePrefix
import SectorLisp.AssemblyReaderNameSpace
import SectorLisp.X86.ReaderTokenSourceResources

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Whole READ resources construct the real182 scanner prefix and pass the
combined resource/name-region budget to its185 continuation. The original
spare interval and source-end room are derived for that same actual prefix;
there is no post-CALL or post-scan RAM/resource premise. -/
theorem get_object_reader_whole_prefix {reader output : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult} {value : Ptr}
    {events : List BiosEvent} {budget objectBudget limit : Nat}
    (certificate : AssemblyReader.ReadStack (tokenReaderContext before) reader output value events budget)
    (whole : AssemblyReader.ReaderWholeResources reader output (before.regs .sp).toNat budget limit)
    (spare : ReaderSpareBytes before reader.finish limit) (smaller : objectBudget≤budget)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    (supply : TokenScanFirmwareSupply (32768+4*reader.eval.data.next) reader.records reader.finish)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*reader.eval.data.next) reader.records reader.finish)
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before) (entry : before.ip=182)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (zero : readByteReg before .bh=0) :
    ∃ (count : Nat) (middle : State) (after : BiosWorld), ArchitectureCore.Steps count before middle ∧
      BiosExecution count before middle world after (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧
      GetObjectReaderPrefixPost reader before middle after result ∧
      AssemblyReader.ReaderWholeResources (AssemblyReader.scanState (tokenReaderContext before) reader result)
        output (middle.regs .sp).toNat objectBudget limit ∧
      ReaderSpareBytes middle (AssemblyReader.scanState (tokenReaderContext before) reader result).finish limit ∧
      32768+4*(AssemblyReader.scanState (tokenReaderContext before) reader result).eval.data.next+
        result.token.length+1<65536 := by
  have semantic := AssemblyReader.read_stack_semantics certificate
  have heap := AssemblyReader.read_heap_frame semantic
  have names := AssemblyReader.read_name_frame semantic
  have allowance := AssemblyReader.read_stack_local certificate
  change 16≤budget at allowance
  have input := AssemblyReader.reader_budget_scan_resources heap.1 names.1 whole.resources (by omega)
  have scratch : 32768+4*reader.eval.data.next+world.keys.length+1<65536 := by
    simpa only [rep.environment] using input.scratch
  have limitFloor := whole.names.limitFloor
  obtain ⟨count,middle,after,steps,bios,pre,preserved⟩ := get_object_reader_spare_prefix_forward spare (by omega)
    supply assumptions rep code entry scratch forward cs es ss input.lower input.upper input.fields input.table zero observed
  have continuation := AssemblyReader.reader_whole_resources_scan (context := tokenReaderContext before)
    observed whole smaller
  have actualWhole : AssemblyReader.ReaderWholeResources (AssemblyReader.scanState (tokenReaderContext before) reader result)
      output (middle.regs .sp).toNat objectBudget limit := by simpa only [pre.stack] using continuation
  have sourceRoom := reader_scan_token_source_room observed heap.1 whole.resources
  exact ⟨count,middle,after,steps,bios,pre,actualWhole,preserved,sourceRoom⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_reader_whole_prefix
