import SectorLisp.AssemblyReaderScanResources
import SectorLisp.X86.GetListReaderPreparedPrefix

namespace SectorLisp.X86

/-- Whole-list semantic budgets derive actual288 scanner input premises and
all prepared head-entry relations, preserving the unified continuation budget.
Closing and nonclosing tokens are both admitted. Recursive branch execution
and correctness remain the subsequent induction obligation. -/
theorem get_list_reader_budget_prefix {reader output : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult} {value : Ptr} {events : List BiosEvent} {budget : Nat}
    (certificate : AssemblyReader.ListStack (tokenReaderContext before) reader output value events budget)
    (resources : AssemblyReader.ReaderResources reader output (before.regs .sp).toNat budget)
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
      (middle.regs .di).toNat=32768+4*reader.eval.data.next+result.token.length ∧
      0<result.token.length ∧
      AssemblyReader.ReaderResources (AssemblyReader.scanState (tokenReaderContext before) reader result)
        output (middle.regs .sp).toNat budget := by
  have semantic := AssemblyReader.list_stack_semantics certificate
  have heap := AssemblyReader.read_list_heap_frame semantic
  have names := AssemblyReader.read_list_name_frame semantic
  have allowance := AssemblyReader.list_stack_local certificate
  change 16≤budget at allowance
  have input := AssemblyReader.reader_budget_scan_resources heap.1 names.1 resources (by omega)
  have scratch : 32768+4*reader.eval.data.next+world.keys.length+1<65536 := by
    simpa only [rep.environment] using input.scratch
  obtain ⟨count,middle,after,steps,bios,post,classification,destination,nonempty⟩ :=
    get_list_reader_prepared_prefix_forward supply assumptions rep code entry scratch forward cs es ss
      input.lower input.upper input.fields input.table zero observed
  have continuation := AssemblyReader.reader_resources_scan (context := tokenReaderContext before) observed resources (Nat.le_refl budget)
  have actualResources : AssemblyReader.ReaderResources (AssemblyReader.scanState (tokenReaderContext before) reader result)
      output (middle.regs .sp).toNat budget := by simpa only [post.stack] using continuation
  exact ⟨count,middle,after,steps,bios,post,classification,destination,nonempty,actualResources⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_reader_budget_prefix
