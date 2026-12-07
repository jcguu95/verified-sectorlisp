import SectorLisp.X86.GetListObjectReaderEntry
import SectorLisp.X86.ReaderProcedurePost
import SectorLisp.X86.InternCallerGuards

namespace SectorLisp.X86

/-- The head continuation's general return restores GetList's original SP
and reaches PUSH298. It retains the original higher caller words even if
reading a nested head allocated and updated CX. -/
structure GetListHeadReturnPost (output : AssemblyReader.ReaderState)
    (before out : State) (after : BiosWorld) (head : Ptr) : Prop where
  representation : AssemblyReaderRep output out after
  code : RuntimeCodeLoaded out
  entry : out.ip=298
  stack : out.regs .sp=before.regs .sp
  headWord : out.regs .ax=encodePtr head
  headBound : PtrInHeap output.eval.data.next head
  segments : out.segments=before.segments
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap
  bx : out.regs .bx=before.regs .bx
  caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
    loadWord out .ss offset=loadWord before .ss offset

/-- Compose the fetched CALL295 entry with a head theorem's return contract.
The complete ReadObject refinement must derive that contract together with
its semantic and actual execution; no full head correctness is claimed here. -/
theorem get_list_head_return_bridge {input output : AssemblyReader.ReaderState}
    {before called out : State} {world after : BiosWorld} {scratch : Nat} {token : List Byte} {head : Ptr}
    (pre : GetListObjectEntryPost input.eval before called scratch token input.records input.finish world)
    (post : ReaderProcedurePost input output called out after head) :
    GetListHeadReturnPost output before out after head := by
  have stack : out.regs .sp=before.regs .sp := by
    rw [post.stack,pre.stack]
    exact intern_saved_stack_pop _
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord out .ss offset=loadWord before .ss offset := by
    intro offset above bounded
    exact (post.caller offset (by rw [pre.stackNat]; omega) bounded).trans
      (pre.callerWords offset above bounded)
  exact ⟨post.representation,post.code,post.returned.trans pre.caller,stack,post.result,post.resultBound,
    post.segments.trans pre.segments,
    post.direction.trans (congrArg (fun flags => flags.direction) pre.flags),
    post.interrupt.trans (congrArg (fun flags => flags.interrupt) pre.flags),
    post.trap.trans (congrArg (fun flags => flags.trap) pre.flags),
    post.bx.trans (pre.registers .bx (by decide)),caller⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_head_return_bridge
