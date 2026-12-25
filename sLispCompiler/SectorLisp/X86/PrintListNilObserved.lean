import SectorLisp.X86.PrintListNilCompletion
import SectorLisp.X86.PrintHeadObserved
import SectorLisp.X86.PrintListCloseObserved

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Every actual124 NIL-tail first return is decomposed into its real head,
five actual saved-CDR tail instructions and actual closing firmware return.
The all-observed head object IH is applied only to the actual child trace and
derived resources. Full original return/heap/byte/caller/raw-register posts
and semantic events follow from ONE observed run, with no selected head or
closing output/count/AF/witness as a premise. -/
theorem print_list_nil_observed_first_return (environment : PrintFirmwareAssumptions)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {parentReserve headReserve address : Nat} {car : Ptr} {marker : Byte}
    {initialRegisters registers : PrintRegisters} {headRequests : List TeletypeRequest}
    {origin out : State} {world after : BiosWorld} {count : Nat} {events : List BiosEvent}
    (resources : PrintMachineResources context semantic names parentReserve origin)
    (cell : semantic.data.heap address=some (car,.atom 0)) (entry : origin.ip=124)
    (source : origin.regs .si=encodeCell address) (readAl : readByteReg origin .al=marker)
    (sameDx : origin.regs .dx=initialRegisters.dx) (headMinimum : 8≤headReserve)
    (budget : headReserve+4≤parentReserve)
    (headIH : PrintObjectObservedGoal context semantic names car (putCharacter initialRegisters marker)
      registers headRequests headReserve)
    (observed : BiosExecutionUntil (fun current => (origin.regs .sp).toNat<(current.regs .sp).toNat)
      count origin out world after events) :
    PrintReturnPost context parentReserve (putCharacter registers (BitVec.ofNat 8 41))
      (properListRequests context marker headRequests) origin out world after ∧
    events=(properListRequests context marker headRequests).map BiosEvent.teletype ∧
    MachineHeap out semantic.data.heap semantic.data.next ∧
    ArchitectureCore.Steps count origin out ∧ BiosExecution count origin out world after events := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(origin.regs .sp).toNat →
      ¬((origin.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨headCount,tailCount,middle,between,headEvents,tailEvents,
    headCost,eventPartition,headEventsSound,afterHead,headCpu,headBios,head,headHeap,tailBound⟩ :=
    print_head_observed_segment environment resources cell entry source readAl sameDx headMinimum budget headIH
      (Nat.le_refl _) excluded observed
  have originLower : 524≤(origin.regs .sp).toNat := by
    have lower := resources.lower
    omega
  have decremented : (origin.regs .sp-2).toNat=(origin.regs .sp).toNat-2 :=
    word_decrement_toNat (origin.regs .sp) 2 (by omega)
  have middleUpper : (middle.regs .sp).toNat+1<32768 := by
    rw [head.stack,decremented]
    have upper := resources.upper
    omega
  have middleBound : (middle.regs .sp).toNat+2≤(origin.regs .sp).toNat := by
    rw [head.stack,decremented]
    omega
  have stored : loadWord middle .ss (middle.regs .sp)=encodePtr (.atom 0) := by
    rw [head.stack]
    exact head.savedTail
  obtain ⟨tailAuxiliary,closeCount,tailCost,afterTail,tailCode,actualTailPost,tailTarget,
    tailSource,tailCpu,tailBios⟩ :=
    print_list_bounded_until_typed head.code head.entry middleUpper middleBound excluded
      headHeap.capacity tailBound stored afterHead
  have nilBound : PtrInHeap semantic.data.next (.atom 0) := tailBound
  have dispatch := print_tail_resources_execution resources head headHeap nilBound headMinimum budget tailAuxiliary
  have closingResources := dispatch.2.2.1
  have tailPost := dispatch.2.2.2.1
  have closingStack := dispatch.2.2.2.2.2.1
  have closingEntry : (printListTailState tailAuxiliary middle (.atom 0)).ip=145 := by
    simpa only [printListTailTarget,if_pos (show (0 : Nat)=0 from rfl),ite_true] using tailTarget
  have closingLower : 518≤((printListTailState tailAuxiliary middle (.atom 0)).regs .sp).toNat := by
    have original := closingResources.lower
    omega
  have closingObserved : BiosExecutionUntil
      (fun current => ((printListTailState tailAuxiliary middle (.atom 0)).regs .sp).toNat<(current.regs .sp).toNat)
      closeCount (printListTailState tailAuxiliary middle (.atom 0)) out between after tailEvents := by
    simpa only [closingStack] using afterTail
  obtain ⟨close,closeEventsSound,closeCpu,closeBios⟩ :=
    print_list_close_observed_first_return environment closingResources.code closingEntry
      closingResources.cs closingResources.ss closingLower closingResources.upper closingResources.context closingObserved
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
  have eventsSound : events=
      (properListRequests context (readByteReg origin .al) headRequests).map BiosEvent.teletype := by
    rw [eventPartition,headEventsSound,closeEventsSound]
    simp only [properListRequests,List.map_append,List.append_assoc]
  exact ⟨by simpa only [readAl] using post,by simpa only [readAl] using eventsSound,
    print_return_heap resources.heap post resources.upper,bios_until_steps observed,bios_until_raw observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_list_nil_observed_first_return
