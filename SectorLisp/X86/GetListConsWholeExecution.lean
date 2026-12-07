import SectorLisp.X86.GetListWholeChildEntries
import SectorLisp.X86.GetListConsResourceExecution
import SectorLisp.X86.GetListTailProcedureBridge

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Whole nonempty295 composition with both recursive induction results.
Head and tail supply actual runs/common posts/remaining spare RAM; all CALL,
PUSH and final Cons steps are derived here. The same tail return supplies the
saved head, result word and actual heap layout. Final Cons preserves spare RAM
as well as the full reader post. Recursive obligations remain explicit until
the mutual proof discharges them; no termination oracle is introduced. -/
theorem get_list_cons_whole_execution {context : AssemblyReader.ReaderContext}
    {input headState tailState : AssemblyReader.ReaderState}
    {before headReturn tailReturn : State} {world headWorld tailWorld : BiosWorld}
    {scratch : Nat} {token : List Byte} {head tail : Ptr} {limit : Nat}
    {headBudget tailBudget headCount tailCount : Nat} {headEvents tailEvents : List BiosEvent}
    (rep : AssemblyReaderRep input before world) (tokenRep : ScratchTokenRep before scratch token)
    (code : RuntimeCodeLoaded before) (entry : before.ip=295) (high : 32768≤scratch)
    (headCertificate : AssemblyReader.ObjectStack context token input headState head headEvents headBudget)
    (tailCertificate : AssemblyReader.ListStack context headState tailState tail tailEvents tailBudget)
    (whole : AssemblyReader.ReaderWholeResources input (AssemblyReader.allocState tailState head tail)
      (before.regs .sp).toNat (AssemblyReader.listStackBudget headBudget tailBudget) limit)
    (headRun : BiosExecution headCount (getListObjectCall before) headReturn world headWorld headEvents)
    (headPost : ReaderProcedurePost input headState (getListObjectCall before) headReturn headWorld head)
    (headSpare : ReaderSpareBytes headReturn headState.finish limit)
    (tailRun : BiosExecution tailCount (getListTailCall headReturn) tailReturn headWorld tailWorld tailEvents)
    (tailPost : ReaderProcedurePost headState tailState (getListTailCall headReturn) tailReturn tailWorld tail)
    (tailSpare : ReaderSpareBytes tailReturn tailState.finish limit)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (bx : before.regs .bx=2) :
    ArchitectureCore.Steps (1+headCount+2+tailCount+8) before (getListCons tailReturn) ∧
      BiosExecution (1+headCount+2+tailCount+8) before (getListCons tailReturn)
        world tailWorld (headEvents++tailEvents) ∧
      ReaderProcedurePost input (AssemblyReader.allocState tailState head tail)
        before (getListCons tailReturn) tailWorld (.cell tailState.eval.data.next) ∧
      ReaderSpareBytes (getListCons tailReturn) (AssemblyReader.allocState tailState head tail).finish limit := by
  have actual := get_list_cons_resource_execution rep tokenRep code entry high headCertificate tailCertificate
    whole.resources headRun headPost tailRun tailPost forward cs es ss bx
  have headSemantic := AssemblyReader.object_stack_semantics headCertificate
  have tailSemantic := AssemblyReader.list_stack_semantics tailCertificate
  have headNames := AssemblyReader.read_object_name_frame headSemantic
  have tailNames := AssemblyReader.read_list_name_frame tailSemantic
  have limitFloor := whole.names.limitFloor
  have finalWithin : tailState.finish≤limit := whole.names.within
  have bounds := AssemblyReader.list_stack_budget_bounds headBudget tailBudget
  have room := whole.resources.stackRoom
  have lower : 514≤(before.regs .sp).toNat := by omega
  have fields : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-2 := by
    intro symbol car cdr defined
    have bound := whole.resources.fields symbol car cdr defined
    omega
  have tableSeparate : input.finish<(before.regs .sp).toNat-2 := by
    have monotone := Nat.le_trans headNames.1 tailNames.1
    omega
  have headEntry := get_list_object_reader_entry rep tokenRep code entry high cs ss lower
    whole.resources.stackUpper fields tableSeparate
  have tailEntry := get_list_whole_tail_entry headCertificate tailCertificate whole headEntry.1 headPost headSpare
    forward cs es ss bx
  have headFrame := get_list_head_return_bridge headEntry.1 headPost
  have headUpper : (headReturn.regs .sp).toNat+1<32768 := by
    rw [headFrame.stack]
    exact whole.resources.stackUpper
  have tailFrame := get_list_tail_procedure_bridge tailEntry.1 tailSemantic tailPost headUpper
  have beforeLower : 4≤(headReturn.regs .sp).toNat := by
    have bound := tailEntry.1.lower
    rw [tailEntry.1.stackNat] at bound
    omega
  have stackNat : (tailReturn.regs .sp).toNat=(headReturn.regs .sp).toNat-2 := by
    rw [tailFrame.stack]
    exact word_decrement_toNat _ 2 (by omega)
  have consLower : 512≤(tailReturn.regs .sp).toNat := by
    have bound := tailEntry.1.lower
    rw [tailEntry.1.stackNat] at bound
    rw [stackNat]
    omega
  have consUpper : (tailReturn.regs .sp).toNat+3<32768 := by rw [stackNat]; omega
  have consRoom : tailState.eval.data.next+1<8192 := whole.resources.heap
  have preserved := get_list_cons_spare_bytes tailSpare tailFrame.representation.evaluation consRoom
    (tailFrame.bx.trans (headFrame.bx.trans bx)) tailFrame.cs tailFrame.ss consLower consUpper
  exact ⟨actual.1,actual.2.1,actual.2.2,preserved⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_cons_whole_execution
