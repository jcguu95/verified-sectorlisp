import SectorLisp.X86.GetListReaderSparePrefix
import SectorLisp.X86.ReaderTokenSourceResources

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Whole-list semantic resources supply the actual288 scanner/save bounds,
source-end room and continuation resources. An original spare interval below
the whole stack floor survives that same CALL/scan/dispatch prefix. Recursive
head/tail correctness remains the subsequent mutual proof obligation. -/
theorem get_list_reader_spare_budget_prefix {reader output : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult} {value : Ptr}
    {events : List BiosEvent} {budget limit : Nat}
    (certificate : AssemblyReader.ListStack (tokenReaderContext before) reader output value events budget)
    (resources : AssemblyReader.ReaderResources reader output (before.regs .sp).toNat budget)
    (spare : ReaderSpareBytes before reader.finish limit) (limitFloor : limit<(before.regs .sp).toNat-budget)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    (supply : TokenScanFirmwareSupply (32768+4*reader.eval.data.next) reader.records reader.finish)
    (assumptions : TokenScanFirmwareAssumptions (32768+4*reader.eval.data.next) reader.records reader.finish)
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before) (entry : before.ip=288)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (zero : readByteReg before .bh=0) :
    ∃ (count : Nat) (middle : State) (after : BiosWorld), ArchitectureCore.Steps count before middle ∧
      BiosExecution count before middle world after (AssemblyReader.scanEvents (tokenReaderContext before) reader result) ∧
      GetListReaderPrefixPost reader before middle after result ∧
      (readByteReg middle .al=40 ↔ result.token=[40]) ∧
      (middle.regs .di).toNat=32768+4*reader.eval.data.next+result.token.length ∧ 0<result.token.length ∧
      ReaderSpareBytes middle (AssemblyReader.scanState (tokenReaderContext before) reader result).finish limit ∧
      AssemblyReader.ReaderResources (AssemblyReader.scanState (tokenReaderContext before) reader result)
        output (middle.regs .sp).toNat budget ∧
      32768+4*(AssemblyReader.scanState (tokenReaderContext before) reader result).eval.data.next+
        result.token.length+1<65536 := by
  have semantic := AssemblyReader.list_stack_semantics certificate
  have heap := AssemblyReader.read_list_heap_frame semantic
  have names := AssemblyReader.read_list_name_frame semantic
  have allowance := AssemblyReader.list_stack_local certificate
  change 16≤budget at allowance
  have input := AssemblyReader.reader_budget_scan_resources heap.1 names.1 resources (by omega)
  have scratch : 32768+4*reader.eval.data.next+world.keys.length+1<65536 := by
    simpa only [rep.environment] using input.scratch
  obtain ⟨count,middle,after,steps,bios,post,classification,destination,nonempty,preserved⟩ :=
    get_list_reader_spare_prefix_forward spare (by omega) supply assumptions rep code entry scratch forward cs es ss
      input.lower input.upper input.fields input.table zero observed
  have continuation := AssemblyReader.reader_resources_scan (context := tokenReaderContext before)
    observed resources (Nat.le_refl budget)
  have actualResources : AssemblyReader.ReaderResources (AssemblyReader.scanState (tokenReaderContext before) reader result)
      output (middle.regs .sp).toNat budget := by simpa only [post.stack] using continuation
  have sourceRoom := reader_scan_token_source_room observed heap.1 resources
  exact ⟨count,middle,after,steps,bios,post,classification,destination,nonempty,preserved,actualResources,sourceRoom⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_reader_spare_budget_prefix
