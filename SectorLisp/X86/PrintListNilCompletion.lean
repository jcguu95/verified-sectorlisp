import SectorLisp.X86.PrintListCallerFrame
import SectorLisp.X86.PrintTailRegisterBridge
import SectorLisp.X86.PrintFirmwareEnvironment

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

def properListRequests (context : PrintContext) (marker : Byte) (headRequests : List TeletypeRequest) :
    List TeletypeRequest :=
  characterRequests context marker++headRequests++characterRequests context (BitVec.ofNat 8 41)

/-- Given an actual proved head run with saved NIL, the remaining actual
five-instruction tail dispatch and closing firmware return the original
caller. Only independent firmware and original resources are added; the
mutual semantic induction will provide the head run and its post. -/
theorem print_list_nil_completion (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {parentReserve headReserve : Nat} {registers : PrintRegisters} {headRequests : List TeletypeRequest}
    {origin middle : State} {world between : BiosWorld} {headCount : Nat}
    (resources : PrintMachineResources context semantic names parentReserve origin)
    (headRun : BiosExecution headCount origin middle world between
      ((characterRequests context (readByteReg origin .al)++headRequests).map BiosEvent.teletype))
    (head : PrintListHeadPost context headReserve registers headRequests (encodePtr (.atom 0)) origin middle world between)
    (headHeap : MachineHeap middle semantic.data.heap semantic.data.next)
    (headMinimum : 8≤headReserve) (budget : headReserve+4≤parentReserve)
    (tailAuxiliary closeAuxiliary : Bool) :
    ∃ count out after,
      ArchitectureCore.Steps count origin out ∧
      BiosExecution count origin out world after
        ((properListRequests context (readByteReg origin .al) headRequests).map BiosEvent.teletype) ∧
      PrintReturnPost context parentReserve (putCharacter registers (BitVec.ofNat 8 41))
        (properListRequests context (readByteReg origin .al) headRequests) origin out world after ∧
      MachineHeap out semantic.data.heap semantic.data.next := by
  have nilBound : PtrInHeap semantic.data.next (.atom 0) := by
    change (0 : Nat)<32768
    decide
  have dispatch := print_tail_resources_execution resources head headHeap nilBound headMinimum budget tailAuxiliary
  have closingResources := dispatch.2.2.1
  have tailPost := dispatch.2.2.2.1
  have closingStack := dispatch.2.2.2.2.2.1
  have closingEntry : (printListTailState tailAuxiliary middle (.atom 0)).ip=145 := by
    simpa only [printListTailTarget,if_pos (show (0 : Nat)=0 from rfl)] using dispatch.2.2.2.2.1
  have closingLower : 518≤((printListTailState tailAuxiliary middle (.atom 0)).regs .sp).toNat := by
    have original := closingResources.lower
    omega
  obtain ⟨closeCount,out,after,closeCpu,closeBios,close⟩ :=
    print_firmware_close_execution environment (world := between) closingResources.code closingEntry
      closingResources.cs closingResources.ss closingLower closingResources.upper closingResources.context closeAuxiliary
  have prefixRun : BiosExecution (headCount+5) origin (printListTailState tailAuxiliary middle (.atom 0))
      world between ((characterRequests context (readByteReg origin .al)++headRequests).map BiosEvent.teletype) := by
    simpa only [printListTailCount,List.append_nil] using bios_execution_append headRun dispatch.2.1
  have run : BiosExecution ((headCount+5)+closeCount) origin out world after
      ((properListRequests context (readByteReg origin .al) headRequests).map BiosEvent.teletype) := by
    simpa only [properListRequests,List.map_append,List.append_assoc] using bios_execution_append prefixRun closeBios
  have bytes : ∀ point, PrintBootProtected parentReserve origin point → out.memory point=origin.memory point := by
    intro point protection
    have closeProtected : PutCharBootProtected (printListTailState tailAuxiliary middle (.atom 0)) point := by
      unfold PutCharBootProtected
      rw [closingStack]
      rcases protection with ⟨boot,bound,outside⟩
      refine ⟨boot,bound,?_⟩
      rcases outside with left | right
      · exact Or.inl (by omega)
      · exact Or.inr right
    exact (close.bytes point closeProtected).trans
      (print_tail_bytes_from_head head tailPost budget protection)
  have post : PrintReturnPost context parentReserve (putCharacter registers (BitVec.ofNat 8 41))
      (properListRequests context (readByteReg origin .al) headRequests) origin out world after :=
    ⟨close.returned.trans (print_list_tail_caller_word head tailPost closingStack resources.ss resources.upper),
      by rw [close.stack,closingStack],
      by rw [close.pair,print_tail_put_character tailPost (BitVec.ofNat 8 41),head.pair],
      close.context,close.code,close.segments.trans (tailPost.segments.trans head.segments),
      close.direction.trans (tailPost.direction.trans head.direction),
      close.interrupt.trans (tailPost.interrupt.trans head.interrupt),
      close.trap.trans (tailPost.trap.trans head.trap),
      fun reg notAx notDx notSi notSp =>
        (close.registers reg notAx notDx notSp).trans
          ((tailPost.registers reg notAx notSi notSp).trans (head.registers reg notAx notDx notSi notSp)),
      bytes,close.queue.trans head.queue,
      by simpa only [properListRequests,head.teletype,List.append_assoc] using close.teletype⟩
  exact ⟨(headCount+5)+closeCount,out,after,bios_execution_steps run,run,post,
    print_return_heap resources.heap post resources.upper⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_list_nil_completion
