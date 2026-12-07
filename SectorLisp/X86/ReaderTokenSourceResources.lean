import SectorLisp.AssemblyReadResources
import SectorLisp.X86.TokenScanBounds
import SectorLisp.X86.GetObjectReaderBudgetPrefix
import SectorLisp.X86.GetListReaderBudgetPrefix

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Actual token length is bounded by the consumed original keys. The whole
semantic scratch budget therefore includes the extra source-end byte required
by InternAppendResources, even after the reader queue has been shortened. -/
theorem reader_scan_token_source_room {reader output : AssemblyReader.ReaderState}
    {result : TokenScanResult} {sp budget : Nat}
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    (heap : reader.eval.data.next≤output.eval.data.next)
    (resources : AssemblyReader.ReaderResources reader output sp budget) :
    32768+4*reader.eval.data.next+result.token.length+1<65536 := by
  have originalRoom := AssemblyReader.reader_scratch_budget_between (stage := reader)
    heap (Nat.le_refl _) resources.scratch
  have initialRoom : (32768+4*reader.eval.data.next)+([] : List Byte).length+
      reader.eval.world.keys.length+1<65536 := by simpa only [List.length_nil,Nat.add_zero] using originalRoom
  exact scan_token_scratch_bound initialRoom observed

/-- Strengthen the genuine READ182 scanner prefix with its derived source
room for the prepared185 continuation. No extra scratch-capacity premise is
introduced; all token relations, actual I/O and continuation resources still
come from the same successful semantic scan and whole resource certificate. -/
theorem get_object_reader_budget_prefix_source_room {reader output : AssemblyReader.ReaderState}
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
        output (middle.regs .sp).toNat objectBudget ∧
      32768+4*(AssemblyReader.scanState (tokenReaderContext before) reader result).eval.data.next+
        result.token.length+1<65536 := by
  have heap := AssemblyReader.read_heap_frame (AssemblyReader.read_stack_semantics certificate)
  have sourceRoom := reader_scan_token_source_room observed heap.1 resources
  obtain ⟨count,middle,after,steps,bios,pre,continuation⟩ := get_object_reader_budget_prefix
    certificate resources smaller observed supply assumptions rep code entry forward cs es ss zero
  exact ⟨count,middle,after,steps,bios,pre,continuation,sourceRoom⟩

/-- Both GetList288 closing and nonclosing prefixes retain the derived token
source-end room. CALL295 preserves the scratch source; its independent append
RAM frame can consequently use this room without assuming a second bound. -/
theorem get_list_reader_budget_prefix_source_room {reader output : AssemblyReader.ReaderState}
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
        output (middle.regs .sp).toNat budget ∧
      32768+4*(AssemblyReader.scanState (tokenReaderContext before) reader result).eval.data.next+
        result.token.length+1<65536 := by
  have heap := AssemblyReader.read_list_heap_frame (AssemblyReader.list_stack_semantics certificate)
  have sourceRoom := reader_scan_token_source_room observed heap.1 resources
  obtain ⟨count,middle,after,steps,bios,pre,classification,destination,nonempty,continuation⟩ :=
    get_list_reader_budget_prefix certificate resources observed supply assumptions rep code entry forward cs es ss zero
  exact ⟨count,middle,after,steps,bios,pre,classification,destination,nonempty,continuation,sourceRoom⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.reader_scan_token_source_room
#print axioms SectorLisp.X86.get_object_reader_budget_prefix_source_room
#print axioms SectorLisp.X86.get_list_reader_budget_prefix_source_room
