import SectorLisp.X86.ReaderMachineRealization
import SectorLisp.X86.ReaderMachineLeaves
import SectorLisp.X86.ReadMachineWholePrefix
import SectorLisp.X86.GetObjectReaderPrefixReturn
import SectorLisp.X86.GetObjectListWholeEntry

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Atomic constructor establishes its machine induction motive outright. -/
theorem object_machine_atom_realizes {reader : AssemblyReader.ReaderState} {token : List Byte}
    (different : token≠[40]) (nonempty : token≠[]) :
    ObjectMachineRealizes token reader (AssemblyReader.internState reader token)
      (.atom (internName token reader.records reader.finish).symbol) [] AssemblyReader.localStackAllowance := by
  intro st world limit whole spare pre
  exact object_machine_atom_execution (AssemblyReader.ObjectStack.atom different nonempty) different whole spare pre

/-- Closing constructor establishes its machine induction motive outright. -/
theorem list_machine_nil_realizes {reader : AssemblyReader.ReaderState} {result : TokenScanResult}
    (environment : ReaderFirmwareEnvironment)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result) (closing : result.token=[41]) :
    ListMachineRealizes reader (AssemblyReader.scanState readerMachineContext reader result) (.atom 0)
      (AssemblyReader.scanEvents readerMachineContext reader result) AssemblyReader.localStackAllowance := by
  intro st world limit whole spare pre
  exact list_machine_nil_execution environment (AssemblyReader.ListStack.nil observed closing) whole spare pre

/-- READ.token composes the constructed182 scanner prefix with the object
induction result at its actual185 continuation, and transports the original
caller post. The child realization is explicitly the induction hypothesis. -/
theorem read_machine_token_realizes {reader output : AssemblyReader.ReaderState}
    {result : TokenScanResult} {value : Ptr} {events : List BiosEvent} {budget : Nat}
    (environment : ReaderFirmwareEnvironment)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    (certificate : AssemblyReader.ObjectStack readerMachineContext result.token
      (AssemblyReader.scanState readerMachineContext reader result) output value events budget)
    (objectIH : ObjectMachineRealizes result.token (AssemblyReader.scanState readerMachineContext reader result)
      output value events budget) :
    ReadMachineRealizes reader output value (AssemblyReader.scanEvents readerMachineContext reader result++events)
      (AssemblyReader.readStackBudget budget) := by
  intro st world limit whole spare pre
  have smaller : budget≤AssemblyReader.readStackBudget budget := Nat.le_max_right _ _
  obtain ⟨prefixCount,middle,scanWorld,prefixSteps,prefixBios,prepared,objectEntry,childWhole,childSpare⟩ :=
    read_machine_whole_prefix environment (AssemblyReader.ReadStack.token observed certificate)
      whole spare smaller observed pre
  obtain ⟨objectCount,out,after,objectSteps,objectBios,post,preserved⟩ := objectIH childWhole childSpare objectEntry
  have context := (reader_machine_entry_context pre).1
  have actualPost : ReaderProcedurePost (AssemblyReader.scanState (tokenReaderContext st) reader result)
      output middle out after value := by simpa only [context] using post
  have common := get_object_reader_prefix_return_transport prepared actualPost whole.resources.stackUpper
  have bios := bios_execution_append prefixBios objectBios
  exact ⟨prefixCount+objectCount,out,after,bios_execution_steps bios,bios,common,preserved⟩

/-- Opening ObjectStack.list passes original whole/spare inputs through real
CMP/JE to288, applies the list induction result there, and returns through the
same dispatcher frame. No extra recursive execution premise is introduced. -/
theorem object_machine_list_realizes {reader output : AssemblyReader.ReaderState}
    {value : Ptr} {events : List BiosEvent} {budget : Nat}
    (certificate : AssemblyReader.ListStack readerMachineContext reader output value events budget)
    (listIH : ListMachineRealizes reader output value events budget) :
    ObjectMachineRealizes [40] reader output value events budget := by
  intro st world limit whole spare pre
  have opening := pre.classification.mpr rfl
  obtain ⟨steps,bios,loaded,represented,target,frame,childWhole,childSpare⟩ :=
    get_object_list_whole_entry whole spare pre.machine.representation pre.machine.code pre.machine.entry opening
  have childEntry : ReaderMachineEntry reader (getObjectDispatch st) world 288 :=
    ⟨represented,loaded,target,frame.direction.trans pre.machine.forward,
      (congrFun frame.segments .cs).trans pre.machine.cs,(congrFun frame.segments .es).trans pre.machine.es,
      (congrFun frame.segments .ss).trans pre.machine.ss,(congrFun frame.registers .bx).trans pre.machine.bx⟩
  obtain ⟨count,out,after,listSteps,listBios,post,preserved⟩ := listIH childWhole childSpare childEntry
  have actual := get_object_list_whole_branch_execution pre.machine.code pre.machine.entry opening
    (AssemblyReader.list_stack_semantics certificate) listBios post preserved
  exact ⟨2+count,out,after,actual.1,actual.2.1,actual.2.2.2.1,actual.2.2.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.object_machine_atom_realizes
#print axioms SectorLisp.X86.list_machine_nil_realizes
#print axioms SectorLisp.X86.read_machine_token_realizes
#print axioms SectorLisp.X86.object_machine_list_realizes
