import SectorLisp.X86.ReaderMachineRealization
import SectorLisp.X86.ListMachineWholePrefix
import SectorLisp.X86.GetListWholeChildEntries
import SectorLisp.X86.GetListConsWholeExecution
import SectorLisp.X86.GetListReaderPrefixReturn

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The nonempty ListStack constructor's machine induction step. A genuine
288 scanner prefix supplies the295 entry; actual CALL295 yields the prepared
head entry and its smaller whole/spare budget. The proved head IH then supplies
actual PUSH298/CALL299 tail entry and its smaller budget. The tail IH and actual
Cons complete the run and original caller post. Both recursive executions are
induction results at derived states, not externally chosen run/post premises. -/
theorem list_machine_cons_realizes {reader headState tailState : AssemblyReader.ReaderState}
    {result : TokenScanResult} {head tail : Ptr} {headEvents tailEvents : List BiosEvent}
    {headBudget tailBudget : Nat}
    (environment : ReaderFirmwareEnvironment)
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result) (nonclosing : result.token≠[41])
    (headCertificate : AssemblyReader.ObjectStack readerMachineContext result.token
      (AssemblyReader.scanState readerMachineContext reader result) headState head headEvents headBudget)
    (tailCertificate : AssemblyReader.ListStack readerMachineContext headState tailState tail tailEvents tailBudget)
    (headIH : ObjectMachineRealizes result.token (AssemblyReader.scanState readerMachineContext reader result)
      headState head headEvents headBudget)
    (tailIH : ListMachineRealizes headState tailState tail tailEvents tailBudget) :
    ListMachineRealizes reader (AssemblyReader.allocState tailState head tail) (.cell tailState.eval.data.next)
      (AssemblyReader.scanEvents readerMachineContext reader result++headEvents++tailEvents)
      (AssemblyReader.listStackBudget headBudget tailBudget) := by
  intro st world limit whole spare pre
  obtain ⟨prefixCount,middle,scanWorld,prefixSteps,prefixBios,prepared,scannedEntry,branchWhole,branchSpare,
      classification,destination,sourceRoom⟩ :=
    list_machine_whole_prefix environment (AssemblyReader.ListStack.cons observed nonclosing headCertificate tailCertificate)
      whole spare observed pre
  have branchEntry : ReaderMachineEntry (AssemblyReader.scanState readerMachineContext reader result) middle scanWorld 295 := by
    simpa only [if_neg nonclosing] using scannedEntry
  obtain ⟨headPre,headRep,headWhole,headSpare,headClassification,headDestination⟩ :=
    get_list_whole_head_entry headCertificate tailCertificate branchWhole branchSpare branchEntry.representation
      prepared.token classification destination branchEntry.code branchEntry.entry branchEntry.cs branchEntry.ss
  have headMachine : ReaderMachineEntry (AssemblyReader.scanState readerMachineContext reader result)
      (getListObjectCall middle) scanWorld 185 :=
    ⟨headRep,headPre.code,headPre.entry,
      (congrArg (fun flags => flags.direction) headPre.flags).trans branchEntry.forward,
      (congrFun headPre.segments .cs).trans branchEntry.cs,(congrFun headPre.segments .es).trans branchEntry.es,
      (congrFun headPre.segments .ss).trans branchEntry.ss,(headPre.registers .bx (by decide)).trans branchEntry.bx⟩
  have headEntry : ReaderObjectMachineEntry (AssemblyReader.scanState readerMachineContext reader result)
      (getListObjectCall middle) scanWorld result.token :=
    ⟨headMachine,headPre.tokenRep,headDestination,headClassification,sourceRoom⟩
  obtain ⟨headCount,headReturn,headWorld,headSteps,headBios,headPost,headSpareOut⟩ :=
    headIH headWhole headSpare headEntry
  obtain ⟨tailPre,tailRep,tailWhole,tailSpare⟩ :=
    get_list_whole_tail_entry headCertificate tailCertificate branchWhole headPre headPost headSpareOut
      branchEntry.forward branchEntry.cs branchEntry.es branchEntry.ss branchEntry.bx
  have headBx : headReturn.regs .bx=2 := headPost.bx.trans headMachine.bx
  have tailEntry : ReaderMachineEntry headState (getListTailCall headReturn) headWorld 288 :=
    ⟨tailRep,tailPre.code,tailPre.entry,tailPre.forward,tailPre.cs,tailPre.es,tailPre.ss,
      (tailPre.registers .bx (by decide)).trans headBx⟩
  obtain ⟨tailCount,tailReturn,tailWorld,tailSteps,tailBios,tailPost,tailSpareOut⟩ :=
    tailIH tailWhole tailSpare tailEntry
  have branch := get_list_cons_whole_execution branchEntry.representation prepared.token branchEntry.code branchEntry.entry
    (by omega) headCertificate tailCertificate branchWhole headBios headPost headSpareOut tailBios tailPost tailSpareOut
    branchEntry.forward branchEntry.cs branchEntry.es branchEntry.ss branchEntry.bx
  have context := (reader_machine_entry_context pre).1
  have actualPost : ReaderProcedurePost (AssemblyReader.scanState (tokenReaderContext st) reader result)
      (AssemblyReader.allocState tailState head tail) middle (getListCons tailReturn) tailWorld
      (.cell tailState.eval.data.next) := by simpa only [context] using branch.2.2.1
  have common := get_list_reader_prefix_return_transport prepared actualPost whole.resources.stackUpper
  have bios : BiosExecution (prefixCount+(1+headCount+2+tailCount+8)) st (getListCons tailReturn) world tailWorld
      (AssemblyReader.scanEvents readerMachineContext reader result++headEvents++tailEvents) := by
    simpa only [List.append_assoc] using bios_execution_append prefixBios branch.2.1
  exact ⟨prefixCount+(1+headCount+2+tailCount+8),getListCons tailReturn,tailWorld,
    bios_execution_steps bios,bios,common,branch.2.2.2⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.list_machine_cons_realizes
