import SectorLisp.X86.PrintListCallerFrame
import SectorLisp.X86.PrintTailRegisterBridge

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

def consListRequests (context : PrintContext) (marker : Byte)
    (headRequests tailRequests : List TeletypeRequest) : List TeletypeRequest :=
  characterRequests context marker++headRequests++tailRequests

/-- The actual four-step cons dispatch derives both successor resources and
the annotated pure tail relation at the actual AL32 register pair. The same
budget is retained for the recursive semantic IH; no tail-machine result is
assumed in this reentry lemma. -/
theorem print_cons_reentry {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {parentReserve headReserve tailReserve tailAddress : Nat} {headRegisters outRegisters : PrintRegisters}
    {headRequests tailRequests : List TeletypeRequest} {origin middle : State} {world between : BiosWorld}
    (resources : PrintMachineResources context semantic names parentReserve origin)
    (head : PrintListHeadPost context headReserve headRegisters headRequests
      (encodePtr (.cell tailAddress)) origin middle world between)
    (headHeap : MachineHeap middle semantic.data.heap semantic.data.next)
    (tailBound : PtrInHeap semantic.data.next (.cell tailAddress)) (headMinimum : 8≤headReserve)
    (headBudget : headReserve+4≤parentReserve) (tailBudget : tailReserve≤parentReserve)
    (meaning : PrintListBudget context semantic names tailAddress (BitVec.ofNat 8 32)
      headRegisters outRegisters tailRequests tailReserve) (auxiliary : Bool) :
    PrintMachineResources context semantic names tailReserve (printListTailState auxiliary middle (.cell tailAddress)) ∧
    (printListTailState auxiliary middle (.cell tailAddress)).ip=124 ∧
    (printListTailState auxiliary middle (.cell tailAddress)).regs .si=encodeCell tailAddress ∧
    PrintListBudget context semantic names tailAddress (BitVec.ofNat 8 32)
      (printRegistersOf (printListTailState auxiliary middle (.cell tailAddress))) outRegisters tailRequests tailReserve := by
  have dispatch := print_tail_resources_execution resources head headHeap tailBound headMinimum headBudget auxiliary
  have post := dispatch.2.2.2.1
  have sameDx : (printRegistersOf (printListTailState auxiliary middle (.cell tailAddress))).dx=headRegisters.dx :=
    (post.registers .dx (by decide) (by decide) (by decide)).trans (congrArg PrintRegisters.dx head.pair)
  exact ⟨print_resources_weaken dispatch.2.2.1 tailBudget,dispatch.2.2.2.2.1,
    dispatch.2.2.2.2.2.2,print_list_budget_same_dx meaning sameDx⟩

/-- Actual head, four-step tail dispatch and proved actual tail execution
compose to the original list caller. The child tail run/post must be supplied
by finite semantic induction at its derived reentry state, not an oracle.
Counts, event order, raw result and parent memory/heap frames are retained. -/
theorem print_list_cons_completion {context : PrintContext} {semantic : AssemblyLisp.EvalState}
    {names : SymbolNames} {parentReserve headReserve tailReserve tailAddress : Nat}
    {headRegisters outRegisters : PrintRegisters} {headRequests tailRequests : List TeletypeRequest}
    {origin middle out : State} {world between after : BiosWorld} {headCount tailCount : Nat}
    (resources : PrintMachineResources context semantic names parentReserve origin)
    (headRun : BiosExecution headCount origin middle world between
      ((characterRequests context (readByteReg origin .al)++headRequests).map BiosEvent.teletype))
    (head : PrintListHeadPost context headReserve headRegisters headRequests
      (encodePtr (.cell tailAddress)) origin middle world between)
    (headHeap : MachineHeap middle semantic.data.heap semantic.data.next)
    (tailBound : PtrInHeap semantic.data.next (.cell tailAddress)) (headMinimum : 8≤headReserve)
    (headBudget : headReserve+4≤parentReserve) (tailBudget : tailReserve≤parentReserve)
    (auxiliary : Bool)
    (tailRun : BiosExecution tailCount (printListTailState auxiliary middle (.cell tailAddress)) out between after
      (tailRequests.map BiosEvent.teletype))
    (tailReturn : PrintReturnPost context tailReserve outRegisters tailRequests
      (printListTailState auxiliary middle (.cell tailAddress)) out between after) :
    ArchitectureCore.Steps ((headCount+4)+tailCount) origin out ∧
    BiosExecution ((headCount+4)+tailCount) origin out world after
      ((consListRequests context (readByteReg origin .al) headRequests tailRequests).map BiosEvent.teletype) ∧
    PrintReturnPost context parentReserve outRegisters
      (consListRequests context (readByteReg origin .al) headRequests tailRequests) origin out world after ∧
    MachineHeap out semantic.data.heap semantic.data.next := by
  have dispatch := print_tail_resources_execution resources head headHeap tailBound headMinimum headBudget auxiliary
  have post := dispatch.2.2.2.1
  have stack := dispatch.2.2.2.2.2.1
  have prefixRun : BiosExecution (headCount+4) origin (printListTailState auxiliary middle (.cell tailAddress)) world between
      ((characterRequests context (readByteReg origin .al)++headRequests).map BiosEvent.teletype) := by
    simpa only [printListTailCount,List.append_nil] using bios_execution_append headRun dispatch.2.1
  have run : BiosExecution ((headCount+4)+tailCount) origin out world after
      ((consListRequests context (readByteReg origin .al) headRequests tailRequests).map BiosEvent.teletype) := by
    simpa only [consListRequests,List.map_append,List.append_assoc] using bios_execution_append prefixRun tailRun
  have bytes : ∀ point, PrintBootProtected parentReserve origin point → out.memory point=origin.memory point := by
    intro point protection
    have tailProtected : PrintBootProtected tailReserve (printListTailState auxiliary middle (.cell tailAddress)) point := by
      unfold PrintBootProtected
      rw [stack]
      rcases protection with ⟨boot,bound,outside⟩
      refine ⟨boot,bound,?_⟩
      rcases outside with left | right
      · exact Or.inl (by omega)
      · exact Or.inr right
    exact (tailReturn.bytes point tailProtected).trans
      (print_tail_bytes_from_head head post headBudget protection)
  have result : PrintReturnPost context parentReserve outRegisters
      (consListRequests context (readByteReg origin .al) headRequests tailRequests) origin out world after :=
    ⟨tailReturn.returned.trans (print_list_tail_caller_word head post stack resources.ss resources.upper),
      by rw [tailReturn.stack,stack],tailReturn.pair,tailReturn.context,tailReturn.code,
      tailReturn.segments.trans (post.segments.trans head.segments),
      tailReturn.direction.trans (post.direction.trans head.direction),
      tailReturn.interrupt.trans (post.interrupt.trans head.interrupt),
      tailReturn.trap.trans (post.trap.trans head.trap),
      fun reg notAx notDx notSi notSp => (tailReturn.registers reg notAx notDx notSi notSp).trans
        ((post.registers reg notAx notSi notSp).trans (head.registers reg notAx notDx notSi notSp)),
      bytes,tailReturn.queue.trans head.queue,
      by simpa only [consListRequests,head.teletype,List.append_assoc] using tailReturn.teletype⟩
  exact ⟨bios_execution_steps run,run,result,print_return_heap resources.heap result resources.upper⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_cons_reentry
#print axioms SectorLisp.X86.print_list_cons_completion
