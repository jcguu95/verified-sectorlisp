import SectorLisp.X86.GetListTailProcedureBridge
import SectorLisp.X86.GetListConsReaderRep
import SectorLisp.X86.GetListConsCallerReturn

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- The recursive tail's derived general return contract and semantic heap
frame provide the actual inputs to the final eight instructions. The resulting
allocation returns to the caller word present before PUSH298/CALL299 and
preserves every original higher caller word. CX may change to the new frontier.
This composes a tail theorem; it does not assume or prove the complete reader's
termination independently of its recursive semantic and execution obligations. -/
theorem get_list_tail_cons_return {context : AssemblyReader.ReaderContext}
    {input output : AssemblyReader.ReaderState} {before called st : State}
    {world after : BiosWorld} {head tail : Ptr} {events : List BiosEvent}
    (pre : GetListTailEntryPost input.eval before called head input.records input.finish world)
    (semantic : AssemblyReader.ReadList context input output tail events)
    (post : ReaderProcedurePost input output called st after tail)
    (upper : (before.regs .sp).toNat+1<32768)
    (bx : before.regs .bx=2) (room : output.eval.data.next+1<8192) :
    ArchitectureCore.Steps 8 st (getListCons st) ∧
      BiosExecution 8 st (getListCons st) after after [] ∧
      ReaderProcedurePost input (AssemblyReader.allocState output head tail)
        before (getListCons st) after (.cell output.eval.data.next) := by
  have bridge := get_list_tail_procedure_bridge pre semantic post upper
  have beforeLower : 4≤(before.regs .sp).toNat := by
    have lower := pre.lower
    rw [pre.stackNat] at lower
    omega
  have stackNat : (st.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [bridge.stack]
    exact word_decrement_toNat _ 2 (by omega)
  have lower : 512≤(st.regs .sp).toNat := by
    have limit := pre.lower
    rw [pre.stackNat] at limit
    rw [stackNat]
    omega
  have bound : (st.regs .sp).toNat+3<32768 := by rw [stackNat]; omega
  have actual := get_list_cons_reader_rep bridge.representation bridge.savedHead bridge.tailWord
    bridge.headBound bridge.tailBound bridge.code bridge.entry room (bridge.bx.trans bx)
    bridge.cs bridge.ss lower bound
  have allocation := actual.2.2.2.2
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord (getListCons st) .ss offset=loadWord before .ss offset := by
    intro offset above bounded
    have tailFrame := post.caller offset (by rw [pre.stackNat]; omega) bounded
    exact (allocation.callerWords offset (by rw [stackNat]; omega) bounded).trans
      (tailFrame.trans (pre.callerWords offset above bounded))
  have savedReturn : loadWord st .ss (st.regs .sp+2)=loadWord before .ss (before.regs .sp) := by
    rw [bridge.stack,intern_saved_stack_pop]
    exact (post.caller (before.regs .sp) (by rw [pre.stackNat]; omega) upper).trans
      (pre.callerWords (before.regs .sp) (Nat.le_refl _) upper)
  have finalStack : (getListCons st).regs .sp=before.regs .sp+2 := by
    rw [allocation.stack,bridge.stack,show (4 : Word)=2+2 from by decide,
      ←BitVec.add_assoc,intern_saved_stack_pop]
  have returned : ReaderProcedurePost input (AssemblyReader.allocState output head tail)
      before (getListCons st) after (.cell output.eval.data.next) := by
    exact ⟨actual.2.2.1,allocation.code,allocation.resultWord,allocation.resultBound,
      allocation.returned.trans savedReturn,finalStack,allocation.segments.trans bridge.segments,
      (congrArg (fun flags => flags.direction) allocation.flags).trans
        (post.direction.trans (congrArg (fun flags => flags.direction) pre.flags)),
      (congrArg (fun flags => flags.interrupt) allocation.flags).trans
        (post.interrupt.trans (congrArg (fun flags => flags.interrupt) pre.flags)),
      (congrArg (fun flags => flags.trap) allocation.flags).trans
        (post.trap.trans (congrArg (fun flags => flags.trap) pre.flags)),
      caller,allocation.bx.trans bridge.bx⟩
  exact ⟨actual.1,actual.2.1,returned⟩

/-- Any actual first-caller-return suffix from the derived final Cons inputs
has the same eight-step allocated result, world and empty event trace. The
postcondition is obtained from the fetched allocation proof, not assumed of
that observed suffix. Recursive tail correctness remains an explicit input. -/
theorem get_list_tail_cons_observed_return {context : AssemblyReader.ReaderContext}
    {input output : AssemblyReader.ReaderState} {before called st out : State}
    {world after finalWorld : BiosWorld} {head tail : Ptr} {events finalEvents : List BiosEvent}
    {count : Nat}
    (pre : GetListTailEntryPost input.eval before called head input.records input.finish world)
    (semantic : AssemblyReader.ReadList context input output tail events)
    (post : ReaderProcedurePost input output called st after tail)
    (upper : (before.regs .sp).toNat+1<32768)
    (bx : before.regs .bx=2) (room : output.eval.data.next+1<8192)
    (run : BiosExecutionUntil (internCallerBoundary before) count st out after finalWorld finalEvents) :
    count=8 ∧ out=getListCons st ∧ finalWorld=after ∧ finalEvents=[] ∧
      ReaderProcedurePost input (AssemblyReader.allocState output head tail)
        before out finalWorld (.cell output.eval.data.next) := by
  have bridge := get_list_tail_procedure_bridge pre semantic post upper
  have beforeLower : 4≤(before.regs .sp).toNat := by
    have lower := pre.lower
    rw [pre.stackNat] at lower
    omega
  have stackNat : (st.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [bridge.stack]
    exact word_decrement_toNat _ 2 (by omega)
  have lower : 512≤(st.regs .sp).toNat := by
    have limit := pre.lower
    rw [pre.stackNat] at limit
    rw [stackNat]
    omega
  have bound : (st.regs .sp).toNat+3<32768 := by rw [stackNat]; omega
  obtain ⟨countSame,outSame,worldSame,empty,_⟩ := get_list_cons_caller_return
    bridge.representation.evaluation bridge.savedHead bridge.tailWord bridge.headBound bridge.tailBound
    bridge.code bridge.entry room (bridge.bx.trans bx) bridge.cs bridge.ss lower bound bridge.stack run
  have common := (get_list_tail_cons_return pre semantic post upper bx room).2.2
  refine ⟨countSame,outSame,worldSame,empty,?_⟩
  rw [outSame,worldSame]
  exact common

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_tail_cons_return
#print axioms SectorLisp.X86.get_list_tail_cons_observed_return
