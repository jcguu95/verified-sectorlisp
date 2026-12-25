import SectorLisp.X86.GetListConsBranchExecution
import SectorLisp.AssemblyReadNames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- Resource form of the nonempty295 inductive composition. Only the computed
final table/heap bounds are supplied: semantic name monotonicity derives the
initial CALL table floor and the head-return recursive table floor, while the
final heap bound supplies the actual last Cons space. Recursive head/tail
execution and correctness remain explicit induction obligations, not part of
these resource bounds or an assumed whole-reader successful post. -/
theorem get_list_cons_branch_budget {context : AssemblyReader.ReaderContext}
    {input headState tailState : AssemblyReader.ReaderState}
    {before headReturn tailReturn : State} {world headWorld tailWorld : BiosWorld}
    {scratch : Nat} {token : List Byte} {head tail : Ptr}
    {headCount tailCount : Nat} {headEvents tailEvents : List BiosEvent}
    (rep : AssemblyReaderRep input before world) (tokenRep : ScratchTokenRep before scratch token)
    (code : RuntimeCodeLoaded before) (entry : before.ip=295) (high : 32768≤scratch)
    (headSemantic : AssemblyReader.ReadObject context token input headState head headEvents)
    (headRun : BiosExecution headCount (getListObjectCall before) headReturn world headWorld headEvents)
    (headPost : ReaderProcedurePost input headState (getListObjectCall before) headReturn headWorld head)
    (tailSemantic : AssemblyReader.ReadList context headState tailState tail tailEvents)
    (tailRun : BiosExecution tailCount (getListTailCall headReturn) tailReturn headWorld tailWorld tailEvents)
    (tailPost : ReaderProcedurePost headState tailState (getListTailCall headReturn) tailReturn tailWorld tail)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 526≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (fields : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-14)
    (finalTable : (AssemblyReader.allocState tailState head tail).finish<(before.regs .sp).toNat-14)
    (finalHeap : (AssemblyReader.allocState tailState head tail).eval.data.next<8192)
    (bx : before.regs .bx=2) :
    ArchitectureCore.Steps (1+headCount+2+tailCount+8) before (getListCons tailReturn) ∧
      BiosExecution (1+headCount+2+tailCount+8) before (getListCons tailReturn)
        world tailWorld (headEvents++tailEvents) ∧
      ReaderProcedurePost input (AssemblyReader.allocState tailState head tail)
        before (getListCons tailReturn) tailWorld (.cell tailState.eval.data.next) := by
  have headTable : headState.finish<(before.regs .sp).toNat-14 :=
    AssemblyReader.read_list_initial_name_bound tailSemantic finalTable
  have initialTable : input.finish<(before.regs .sp).toNat-14 :=
    AssemblyReader.read_object_initial_name_bound headSemantic headTable
  have prepared := get_list_object_reader_entry rep tokenRep code entry high cs ss (by omega) upper
    (by intro symbol car cdr defined; have below := fields symbol car cdr defined; omega)
    (by omega)
  have room : tailState.eval.data.next+1<8192 := finalHeap
  exact get_list_cons_branch_execution prepared.1 headSemantic headRun headPost tailSemantic tailRun tailPost
    forward cs es ss lower upper fields headTable bx room

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_cons_branch_budget
