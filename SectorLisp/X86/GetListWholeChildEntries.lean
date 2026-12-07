import SectorLisp.AssemblyReaderNameSpace
import SectorLisp.X86.GetListObjectReaderEntry
import SectorLisp.X86.GetListHeadTailEntry
import SectorLisp.X86.ReaderCallSpareBytes

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Whole cons resources and the genuine prepared token derive the actual
CALL295 head entry, head's smaller whole budget, full reader representation,
spare RAM and token/AL/DI relations. No successful head result is supplied. -/
theorem get_list_whole_head_entry {context : AssemblyReader.ReaderContext}
    {input headState tailState : AssemblyReader.ReaderState} {before : State} {world : BiosWorld}
    {token : List Byte} {head tail : Ptr} {headEvents tailEvents : List BiosEvent} {headBudget tailBudget limit : Nat}
    (headCertificate : AssemblyReader.ObjectStack context token input headState head headEvents headBudget)
    (tailCertificate : AssemblyReader.ListStack context headState tailState tail tailEvents tailBudget)
    (whole : AssemblyReader.ReaderWholeResources input (AssemblyReader.allocState tailState head tail)
      (before.regs .sp).toNat (AssemblyReader.listStackBudget headBudget tailBudget) limit)
    (spare : ReaderSpareBytes before input.finish limit)
    (rep : AssemblyReaderRep input before world) (tokenRep : ScratchTokenRep before (32768+4*input.eval.data.next) token)
    (classification : readByteReg before .al=40 ↔ token=[40])
    (destination : (before.regs .di).toNat=32768+4*input.eval.data.next+token.length)
    (code : RuntimeCodeLoaded before) (entry : before.ip=295)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0) :
    GetListObjectEntryPost input.eval before (getListObjectCall before) (32768+4*input.eval.data.next)
      token input.records input.finish world ∧ AssemblyReaderRep input (getListObjectCall before) world ∧
      AssemblyReader.ReaderWholeResources input headState ((getListObjectCall before).regs .sp).toNat headBudget limit ∧
      ReaderSpareBytes (getListObjectCall before) input.finish limit ∧
      (readByteReg (getListObjectCall before) .al=40 ↔ token=[40]) ∧
      ((getListObjectCall before).regs .di).toNat=32768+4*input.eval.data.next+token.length := by
  have children := AssemblyReader.reader_whole_resources_list_children headCertificate tailCertificate whole
  have headNames := AssemblyReader.read_object_name_frame (AssemblyReader.object_stack_semantics headCertificate)
  have tailNames := AssemblyReader.read_list_name_frame (AssemblyReader.list_stack_semantics tailCertificate)
  have finalWithin : tailState.finish≤limit := whole.names.within
  have limitFloor := whole.names.limitFloor
  have bounds := AssemblyReader.list_stack_budget_bounds headBudget tailBudget
  have room := whole.resources.stackRoom
  have lower : 514≤(before.regs .sp).toNat := by omega
  have fields : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-2 := by
    intro symbol car cdr defined
    have bound := whole.resources.fields symbol car cdr defined
    omega
  have tableSeparate : input.finish<(before.regs .sp).toNat-2 := by
    have initialWithin := Nat.le_trans headNames.1 tailNames.1
    omega
  have actual := get_list_object_reader_entry rep tokenRep code entry (by omega) cs ss lower
    whole.resources.stackUpper fields tableSeparate
  have childWhole : AssemblyReader.ReaderWholeResources input headState
      ((getListObjectCall before).regs .sp).toNat headBudget limit := by
    rw [actual.1.stackNat]
    exact children.1
  have childSpare := get_list_object_call_spare_bytes spare rep.evaluation.heap.ds cs ss lower
    whole.resources.stackUpper (by omega)
  have ax := actual.1.registers .ax (by decide)
  have al : readByteReg (getListObjectCall before) .al=readByteReg before .al := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ax]
  have childDestination : ((getListObjectCall before).regs .di).toNat=32768+4*input.eval.data.next+token.length := by
    rw [actual.1.registers .di (by decide)]
    exact destination
  exact ⟨actual.1,actual.2,childWhole,childSpare,by rw [al]; exact classification,childDestination⟩

/-- A proved head return and its spare suffix derive the actual PUSH298 /
CALL299 tail entry with tail's whole resource budget and original common spare
limit. Head correctness/spare preservation is the explicit induction result;
no recursive tail machine output or post-CALL invariant is assumed. -/
theorem get_list_whole_tail_entry {context : AssemblyReader.ReaderContext}
    {input headState tailState : AssemblyReader.ReaderState} {before called headReturn : State}
    {world headWorld : BiosWorld} {scratch : Nat} {token : List Byte} {head tail : Ptr}
    {headEvents tailEvents : List BiosEvent} {headBudget tailBudget limit : Nat}
    (headCertificate : AssemblyReader.ObjectStack context token input headState head headEvents headBudget)
    (tailCertificate : AssemblyReader.ListStack context headState tailState tail tailEvents tailBudget)
    (whole : AssemblyReader.ReaderWholeResources input (AssemblyReader.allocState tailState head tail)
      (before.regs .sp).toNat (AssemblyReader.listStackBudget headBudget tailBudget) limit)
    (pre : GetListObjectEntryPost input.eval before called scratch token input.records input.finish world)
    (headPost : ReaderProcedurePost input headState called headReturn headWorld head)
    (headSpare : ReaderSpareBytes headReturn headState.finish limit)
    (forward : before.flags.direction=false)
    (cs : before.segments .cs=0x7c0) (es : before.segments .es=0x7c0) (ss : before.segments .ss=0x7c0)
    (bx : before.regs .bx=2) :
    GetListTailEntryPost headState.eval headReturn (getListTailCall headReturn) head headState.records headState.finish headWorld ∧
      AssemblyReaderRep headState (getListTailCall headReturn) headWorld ∧
      AssemblyReader.ReaderWholeResources headState tailState ((getListTailCall headReturn).regs .sp).toNat tailBudget limit ∧
      ReaderSpareBytes (getListTailCall headReturn) headState.finish limit := by
  have children := AssemblyReader.reader_whole_resources_list_children headCertificate tailCertificate whole
  have headSemantic := AssemblyReader.object_stack_semantics headCertificate
  have tailSemantic := AssemblyReader.list_stack_semantics tailCertificate
  have tailNames := AssemblyReader.read_list_name_frame tailSemantic
  have tailLocal := AssemblyReader.list_stack_local tailCertificate
  change 16≤tailBudget at tailLocal
  have bounds := AssemblyReader.list_stack_budget_bounds headBudget tailBudget
  have room := whole.resources.stackRoom
  have limitFloor := whole.names.limitFloor
  have finalWithin : tailState.finish≤limit := whole.names.within
  have fields : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-14 := by
    intro symbol car cdr defined
    have bound := whole.resources.fields symbol car cdr defined
    omega
  have headTable : headState.finish<(before.regs .sp).toNat-14 := by
    have monotone := tailNames.1
    omega
  have actual := get_list_head_tail_entry pre headSemantic headPost forward cs es ss (by omega)
    whole.resources.stackUpper fields headTable bx
  have bridge := get_list_head_return_bridge pre headPost
  have childWhole : AssemblyReader.ReaderWholeResources headState tailState
      ((getListTailCall headReturn).regs .sp).toNat tailBudget limit := by
    rw [actual.1.stackNat,bridge.stack]
    exact children.2
  have childSpare := get_list_tail_call_spare_bytes headSpare bridge.representation.evaluation.heap.ds
    ((congrFun bridge.segments .cs).trans cs) ((congrFun bridge.segments .ss).trans ss)
    (by rw [bridge.stack]; omega) (by rw [bridge.stack]; exact whole.resources.stackUpper)
    (by rw [bridge.stack]; omega)
  exact ⟨actual.1,actual.2,childWhole,childSpare⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_whole_head_entry
#print axioms SectorLisp.X86.get_list_whole_tail_entry
