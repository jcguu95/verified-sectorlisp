import SectorLisp.AssemblyReadResources
import SectorLisp.X86.GetListConsBranchBudget

namespace SectorLisp.X86

/-- Actual nonempty295 composition from the unified whole semantic resource
budget. The caller no longer supplies separate head-table floors, final Cons
space or handwritten SP526/field14 premises. Recursive runs/posts remain the
explicit induction hypotheses; this does not assert the complete mutual
reader machine theorem before those hypotheses have been proved. -/
theorem get_list_cons_resource_execution {context : AssemblyReader.ReaderContext}
    {input headState tailState : AssemblyReader.ReaderState}
    {before headReturn tailReturn : State} {world headWorld tailWorld : BiosWorld}
    {scratch : Nat} {token : List Byte} {head tail : Ptr}
    {headBudget tailBudget headCount tailCount : Nat} {headEvents tailEvents : List BiosEvent}
    (rep : AssemblyReaderRep input before world) (tokenRep : ScratchTokenRep before scratch token)
    (code : RuntimeCodeLoaded before) (entry : before.ip=295) (high : 32768≤scratch)
    (headCertificate : AssemblyReader.ObjectStack context token input headState head headEvents headBudget)
    (tailCertificate : AssemblyReader.ListStack context headState tailState tail tailEvents tailBudget)
    (resources : AssemblyReader.ReaderResources input (AssemblyReader.allocState tailState head tail)
      (before.regs .sp).toNat (AssemblyReader.listStackBudget headBudget tailBudget))
    (headRun : BiosExecution headCount (getListObjectCall before) headReturn world headWorld headEvents)
    (headPost : ReaderProcedurePost input headState (getListObjectCall before) headReturn headWorld head)
    (tailRun : BiosExecution tailCount (getListTailCall headReturn) tailReturn headWorld tailWorld tailEvents)
    (tailPost : ReaderProcedurePost headState tailState (getListTailCall headReturn) tailReturn tailWorld tail)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (bx : before.regs .bx=2) :
    ArchitectureCore.Steps (1+headCount+2+tailCount+8) before (getListCons tailReturn) ∧
      BiosExecution (1+headCount+2+tailCount+8) before (getListCons tailReturn)
        world tailWorld (headEvents++tailEvents) ∧
      ReaderProcedurePost input (AssemblyReader.allocState tailState head tail)
        before (getListCons tailReturn) tailWorld (.cell tailState.eval.data.next) := by
  have headSemantic := AssemblyReader.object_stack_semantics headCertificate
  have tailSemantic := AssemblyReader.list_stack_semantics tailCertificate
  have tailLocal := AssemblyReader.list_stack_local tailCertificate
  change 16≤tailBudget at tailLocal
  have bounds := AssemblyReader.list_stack_budget_bounds headBudget tailBudget
  have room := resources.stackRoom
  have lower : 526≤(before.regs .sp).toNat := by omega
  have fields : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-14 := by
    intro symbol car cdr defined
    have below := resources.fields symbol car cdr defined
    omega
  have finalTable : (AssemblyReader.allocState tailState head tail).finish<(before.regs .sp).toNat-14 := by
    have bound := resources.table
    omega
  exact get_list_cons_branch_budget rep tokenRep code entry high headSemantic headRun headPost
    tailSemantic tailRun tailPost forward cs es ss lower resources.stackUpper fields finalTable resources.heap bx

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_cons_resource_execution
