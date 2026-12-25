import SectorLisp.AssemblyReaderScanResources
import SectorLisp.X86.GetObjectReaderPrefixReturn

namespace SectorLisp.X86

/-- The whole READ semantic stack/resource certificate supplies the real
initial182 scanner premises and the object continuation's smaller budget.
Actual initial code/segments, finite supply and independent ABI remain explicit.
No intermediate token post or resource premise is a caller input. -/
theorem get_object_reader_budget_prefix {reader output : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {result : TokenScanResult} {value : Ptr} {events : List BiosEvent}
    {budget objectBudget : Nat}
    (certificate : AssemblyReader.ReadStack (tokenReaderContext before) reader output value events budget)
    (resources : AssemblyReader.ReaderResources reader output (before.regs .sp).toNat budget)
    (smaller : objectBudget≤budget)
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
      AssemblyReader.ReaderResources (AssemblyReader.scanState (tokenReaderContext before) reader result)
        output (middle.regs .sp).toNat objectBudget := by
  have semantic := AssemblyReader.read_stack_semantics certificate
  have heap := AssemblyReader.read_heap_frame semantic
  have names := AssemblyReader.read_name_frame semantic
  have allowance := AssemblyReader.read_stack_local certificate
  change 16≤budget at allowance
  have input := AssemblyReader.reader_budget_scan_resources heap.1 names.1 resources (by omega)
  have scratch : 32768+4*reader.eval.data.next+world.keys.length+1<65536 := by
    simpa only [rep.environment] using input.scratch
  obtain ⟨count,middle,after,steps,bios,post⟩ := get_object_reader_prefix_forward supply assumptions rep code entry
    scratch forward cs es ss input.lower input.upper input.fields input.table zero observed
  exact ⟨count,middle,after,steps,bios,post,get_object_reader_prefix_resources observed resources smaller post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_reader_budget_prefix
