import SectorLisp.X86.ReaderProcedurePost
import SectorLisp.X86.GetListTailReturnBridge
import SectorLisp.X86.GetListTailEntryResources
import SectorLisp.AssemblyReadHeap
import SectorLisp.X86.InternCallerGuards

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- Compose derived PUSH/CALL inputs with a recursive tail's common return
contract. The semantic tail derivation supplies heap growth, so preserving the
head word does not stand in for proving its pointer remains in bounds.
This is a composition lemma; the complete recursive reader theorem must derive
the tail's execution, semantic derivation and return contract together. -/
theorem get_list_tail_procedure_bridge {context : AssemblyReader.ReaderContext}
    {input output : AssemblyReader.ReaderState} {before called out : State}
    {world after : BiosWorld} {head tail : Ptr} {events : List BiosEvent}
    (pre : GetListTailEntryPost input.eval before called head input.records input.finish world)
    (semantic : AssemblyReader.ReadList context input output tail events)
    (post : ReaderProcedurePost input output called out after tail)
    (upper : (before.regs .sp).toNat+1<32768) :
    GetListTailReturnPost output before out after head tail := by
  have beforeLower : 4≤(before.regs .sp).toNat := by
    have lower := pre.lower
    rw [pre.stackNat] at lower
    omega
  have savedNat : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat _ 2 (by omega)
  have stack : out.regs .sp=before.regs .sp-2 := by
    rw [post.stack,pre.stack]
    exact intern_saved_stack_pop _
  have frame : loadWord out .ss (before.regs .sp-2)=loadWord called .ss (before.regs .sp-2) :=
    post.caller (before.regs .sp-2)
      (by rw [pre.stackNat,savedNat]; omega) (by rw [savedNat]; omega)
  have saved : loadWord out .ss (out.regs .sp)=encodePtr head := by
    rw [stack]
    exact frame.trans pre.savedHead
  have headBound := AssemblyReader.read_list_retained_pointer semantic pre.headBound
  have bx := post.bx.trans
    (pre.registers .bx (by decide))
  exact ⟨post.representation,post.code,post.returned.trans pre.caller,stack,saved,post.result,
    headBound,post.resultBound,bx,(congrFun post.segments .cs).trans pre.cs,
    (congrFun post.segments .ss).trans pre.ss,post.segments.trans pre.segments⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_tail_procedure_bridge
