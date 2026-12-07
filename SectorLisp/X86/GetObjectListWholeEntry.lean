import SectorLisp.X86.GetObjectListReaderEntry
import SectorLisp.X86.GetObjectAtomSpareExecution
import SectorLisp.AssemblyReaderNameSpace

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The real opening-byte CMP/JE pair carries the complete arithmetic budget
and original spare RAM into GetList288. There is no CALL save or allocation
in this prefix, and no recursive execution or desired return is a premise. -/
theorem get_object_list_whole_entry {reader output : AssemblyReader.ReaderState}
    {before : State} {world : BiosWorld} {budget limit : Nat}
    (whole : AssemblyReader.ReaderWholeResources reader output (before.regs .sp).toNat budget limit)
    (spare : ReaderSpareBytes before reader.finish limit)
    (rep : AssemblyReaderRep reader before world) (code : RuntimeCodeLoaded before)
    (entry : before.ip=185) (opening : readByteReg before .al=40) :
    ArchitectureCore.Steps 2 before (getObjectDispatch before) ∧
      BiosExecution 2 before (getObjectDispatch before) world world [] ∧
      RuntimeCodeLoaded (getObjectDispatch before) ∧
      AssemblyReaderRep reader (getObjectDispatch before) world ∧
      (getObjectDispatch before).ip=288 ∧
      GetObjectDispatchPost before (getObjectDispatch before) ∧
      AssemblyReader.ReaderWholeResources reader output ((getObjectDispatch before).regs .sp).toNat budget limit ∧
      ReaderSpareBytes (getObjectDispatch before) reader.finish limit := by
  obtain ⟨steps,bios,loaded,represented,target,frame⟩ := get_object_list_reader_entry rep code entry opening
  have transferred : AssemblyReader.ReaderWholeResources reader output
      ((getObjectDispatch before).regs .sp).toNat budget limit := by
    simpa only [frame.registers] using whole
  exact ⟨steps,bios,loaded,represented,target,frame,transferred,get_object_dispatch_spare_bytes spare frame⟩

/-- Compose the actual opening dispatcher with a proved recursive list run.
The list run/post are explicit induction hypotheses. Caller transport retains
the common reader post without a CX frame, and spare RAM comes from that same
list execution. The result is the normative ReadObject.list rule. -/
theorem get_object_list_whole_branch_execution {context : AssemblyReader.ReaderContext}
    {reader output : AssemblyReader.ReaderState} {before out : State} {world after : BiosWorld}
    {value : Ptr} {events : List BiosEvent} {listCount limit : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=185) (opening : readByteReg before .al=40)
    (semantic : AssemblyReader.ReadList context reader output value events)
    (listRun : BiosExecution listCount (getObjectDispatch before) out world after events)
    (post : ReaderProcedurePost reader output (getObjectDispatch before) out after value)
    (spare : ReaderSpareBytes out output.finish limit) :
    ArchitectureCore.Steps (2+listCount) before out ∧
      BiosExecution (2+listCount) before out world after events ∧
      AssemblyReader.ReadObject context [40] reader output value events ∧
      ReaderProcedurePost reader output before out after value ∧ ReaderSpareBytes out output.finish limit := by
  have dispatch := get_object_dispatch_execution code entry world
  have frame := dispatch.2.2.2.1
  have openingCanonical : readByteReg before .al=BitVec.ofNat 8 40 := opening
  have target : (getObjectDispatch before).ip=288 := by
    simpa only [if_pos openingCanonical] using frame.entry
  have whole : BiosExecution (2+listCount) before out world after events := by
    simpa only [List.nil_append] using bios_execution_append dispatch.2.1 listRun
  exact ⟨bios_execution_steps whole,whole,AssemblyReader.ReadObject.list semantic,
    get_object_dispatch_reader_post frame post,spare⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_list_whole_entry
#print axioms SectorLisp.X86.get_object_list_whole_branch_execution
