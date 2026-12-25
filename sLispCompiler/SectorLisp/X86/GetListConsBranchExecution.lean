import SectorLisp.X86.GetListConsBranchPost
import SectorLisp.X86.GetListHeadTailEntry
import SectorLisp.X86.GetListTailConsReturn

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- Construct the whole nonempty branch295 execution from the recursive head
and tail proof obligations. Both CALL saves and the final Cons are fetched
machine executions derived here; only the recursive runs/posts are inputs.
The actual event trace is precisely headEvents ++ tailEvents, and the result
returns to the original295 caller with complete reader representation/frame.
This is the inductive composition step, not a theorem supplying recursive
correctness or termination as an unchecked machine oracle. -/
theorem get_list_cons_branch_execution {context : AssemblyReader.ReaderContext}
    {input headState tailState : AssemblyReader.ReaderState}
    {before headReturn tailReturn : State} {world headWorld tailWorld : BiosWorld}
    {scratch : Nat} {token : List Byte} {head tail : Ptr}
    {headCount tailCount : Nat} {headEvents tailEvents : List BiosEvent}
    (pre : GetListObjectEntryPost input.eval before (getListObjectCall before)
      scratch token input.records input.finish world)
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
    (tableSeparate : headState.finish<(before.regs .sp).toNat-14)
    (bx : before.regs .bx=2) (room : tailState.eval.data.next+1<8192) :
    ArchitectureCore.Steps (1+headCount+2+tailCount+8) before (getListCons tailReturn) ∧
      BiosExecution (1+headCount+2+tailCount+8) before (getListCons tailReturn)
        world tailWorld (headEvents++tailEvents) ∧
      ReaderProcedurePost input (AssemblyReader.allocState tailState head tail)
        before (getListCons tailReturn) tailWorld (.cell tailState.eval.data.next) := by
  have headFrame := get_list_head_return_bridge pre headPost
  have prepared := get_list_head_tail_entry pre headSemantic headPost forward cs es ss lower upper
    fields tableSeparate bx
  have headUpper : (headReturn.regs .sp).toNat+1<32768 := by rw [headFrame.stack]; exact upper
  have allocation := get_list_tail_cons_return prepared.1 tailSemantic tailPost headUpper
    (headFrame.bx.trans bx) room
  have whole : BiosExecution (1+headCount+2+tailCount+8) before (getListCons tailReturn)
      world tailWorld (headEvents++tailEvents) := by
    simpa only [List.nil_append,List.append_nil] using
      bios_execution_append
        (bios_execution_append
          (bios_execution_append (bios_execution_append pre.bios headRun) prepared.1.bios) tailRun)
        allocation.2.1
  have returned : ReaderProcedurePost input (AssemblyReader.allocState tailState head tail)
      before (getListCons tailReturn) tailWorld (.cell tailState.eval.data.next) :=
    get_list_cons_branch_post headFrame allocation.2.2 upper
  exact ⟨bios_execution_steps whole,whole,returned⟩

/-- The pure nonempty-list constructor uses the same head/tail derivations as
its machine composition. The already-observed scan contributes exactly its
own events, before the head and tail events; no dotted-pair or extra scan rule
is added. Machine prefix288-to295 remains a separate refinement obligation. -/
theorem get_list_cons_reader_rule {context : AssemblyReader.ReaderContext}
    {input headState tailState : AssemblyReader.ReaderState} {result : TokenScanResult}
    {head tail : Ptr} {headEvents tailEvents : List BiosEvent}
    (observed : scanToken input.pending [] input.eval.world.keys=some result)
    (nonclosing : result.token≠[BitVec.ofNat 8 41])
    (headSemantic : AssemblyReader.ReadObject context result.token
      (AssemblyReader.scanState context input result) headState head headEvents)
    (tailSemantic : AssemblyReader.ReadList context headState tailState tail tailEvents) :
    AssemblyReader.ReadList context input (AssemblyReader.allocState tailState head tail)
      (.cell tailState.eval.data.next)
      (AssemblyReader.scanEvents context input result++headEvents++tailEvents) :=
  .cons observed nonclosing headSemantic tailSemantic

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_cons_branch_execution
#print axioms SectorLisp.X86.get_list_cons_reader_rule
