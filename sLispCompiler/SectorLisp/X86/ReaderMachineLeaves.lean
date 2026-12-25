import SectorLisp.X86.ReaderMachineEnvironment
import SectorLisp.X86.GetObjectAtomWholeResources
import SectorLisp.X86.GetListNilWholeExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Atomic ObjectStack leaf in the uniform fixed-context machine interface.
Actual token/DI/classification come from the prepared entry; whole resources
and original spare RAM construct the Intern execution without a recursive IH. -/
theorem object_machine_atom_execution {reader output : AssemblyReader.ReaderState}
    {st : State} {world : BiosWorld} {token : List Byte} {value : Ptr}
    {events : List BiosEvent} {budget limit : Nat}
    (certificate : AssemblyReader.ObjectStack readerMachineContext token reader output value events budget)
    (different : token≠[40])
    (whole : AssemblyReader.ReaderWholeResources reader output (st.regs .sp).toNat budget limit)
    (spare : ReaderSpareBytes st reader.finish limit)
    (pre : ReaderObjectMachineEntry reader st world token) :
    ∃ (count : Nat) (out : State) (after : BiosWorld), ArchitectureCore.Steps count st out ∧
      BiosExecution count st out world after events ∧ ReaderProcedurePost reader output st out after value ∧
      ReaderSpareBytes out output.finish limit := by
  obtain ⟨count,out,steps,bios,post,preserved⟩ := get_object_atom_whole_resource_execution certificate different whole spare
    pre.sourceRoom pre.machine.representation pre.token pre.destination pre.classification pre.machine.code pre.machine.entry
    pre.machine.es pre.machine.forward (reader_machine_entry_context pre.machine).2 pre.machine.cs pre.machine.ss
  exact ⟨count,out,world,steps,bios,post,preserved⟩

/-- NIL ListStack leaf constructs the complete real288 scanner/close/shared
XOR/RET run. The uniform environment contributes only BIOS service supply/ABI;
there is no list IH, successful output or post-scan spare-memory premise. -/
theorem list_machine_nil_execution {reader output : AssemblyReader.ReaderState}
    {st : State} {world : BiosWorld} {events : List BiosEvent} {budget limit : Nat}
    (environment : ReaderFirmwareEnvironment)
    (certificate : AssemblyReader.ListStack readerMachineContext reader output (.atom 0) events budget)
    (whole : AssemblyReader.ReaderWholeResources reader output (st.regs .sp).toNat budget limit)
    (spare : ReaderSpareBytes st reader.finish limit) (pre : ReaderMachineEntry reader st world 288) :
    ∃ (count : Nat) (out : State) (after : BiosWorld), ArchitectureCore.Steps count st out ∧
      BiosExecution count st out world after events ∧ ReaderProcedurePost reader output st out after (.atom 0) ∧
      ReaderSpareBytes out output.finish limit := by
  have context := (reader_machine_entry_context pre).1
  have actual : AssemblyReader.ListStack (tokenReaderContext st) reader output (.atom 0) events budget := by
    rw [context]
    exact certificate
  exact get_list_nil_whole_resource_execution actual whole spare (environment.supply reader)
    (environment.assumptions reader) pre.representation pre.code pre.entry pre.forward pre.cs pre.es pre.ss
    (reader_machine_entry_context pre).2

end SectorLisp.X86

#print axioms SectorLisp.X86.object_machine_atom_execution
#print axioms SectorLisp.X86.list_machine_nil_execution
