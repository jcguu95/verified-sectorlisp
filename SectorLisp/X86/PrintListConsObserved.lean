import SectorLisp.X86.PrintListConsCompletion
import SectorLisp.X86.PrintHeadObserved

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Every actual124 cons-tail first return derives its real head and four
saved-CDR tail instructions. The same remaining trace at124, actual AL32,
preserved DX and derived resources discharge the all-observed tail IH.
Original complete parent return/heap/byte/caller/raw-register posts and event
order are obtained from ONE run without a supplied successful tail endpoint. -/
theorem print_list_cons_observed_first_return (environment : PrintFirmwareAssumptions)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {parentReserve headReserve tailReserve address tailAddress : Nat} {car : Ptr} {marker : Byte}
    {initialRegisters registers outRegisters : PrintRegisters}
    {headRequests tailRequests : List TeletypeRequest}
    {origin out : State} {world after : BiosWorld} {count : Nat} {events : List BiosEvent}
    (resources : PrintMachineResources context semantic names parentReserve origin)
    (cell : semantic.data.heap address=some (car,.cell tailAddress)) (entry : origin.ip=124)
    (source : origin.regs .si=encodeCell address) (readAl : readByteReg origin .al=marker)
    (sameDx : origin.regs .dx=initialRegisters.dx) (headMinimum : 8≤headReserve)
    (headBudget : headReserve+4≤parentReserve) (tailBudget : tailReserve≤parentReserve)
    (headIH : PrintObjectObservedGoal context semantic names car (putCharacter initialRegisters marker)
      registers headRequests headReserve)
    (tailIH : PrintListObservedGoal context semantic names tailAddress (BitVec.ofNat 8 32)
      registers outRegisters tailRequests tailReserve)
    (observed : BiosExecutionUntil (fun current => (origin.regs .sp).toNat<(current.regs .sp).toNat)
      count origin out world after events) :
    PrintReturnPost context parentReserve outRegisters
      (consListRequests context marker headRequests tailRequests) origin out world after ∧
    events=(consListRequests context marker headRequests tailRequests).map BiosEvent.teletype ∧
    MachineHeap out semantic.data.heap semantic.data.next ∧
    ArchitectureCore.Steps count origin out ∧ BiosExecution count origin out world after events := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(origin.regs .sp).toNat →
      ¬((origin.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨headCount,tailCount,middle,between,headEvents,tailEvents,
    headCost,eventPartition,headEventsSound,afterHead,headCpu,headBios,head,headHeap,tailBound⟩ :=
    print_head_observed_segment environment resources cell entry source readAl sameDx headMinimum headBudget headIH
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
  have stored : loadWord middle .ss (middle.regs .sp)=encodePtr (.cell tailAddress) := by
    rw [head.stack]
    exact head.savedTail
  obtain ⟨tailAuxiliary,closeCount,tailCost,afterTail,tailCode,actualTailPost,tailTarget,
    tailSource,tailCpu,tailBios⟩ :=
    print_list_bounded_until_typed head.code head.entry middleUpper middleBound excluded
      headHeap.capacity tailBound stored afterHead
  have dispatch := print_tail_resources_execution resources head headHeap tailBound headMinimum headBudget tailAuxiliary
  have tailResources := print_resources_weaken dispatch.2.2.1 tailBudget
  have tailPost := dispatch.2.2.2.1
  have tailStack := dispatch.2.2.2.2.2.1
  have tailEntry : (printListTailState tailAuxiliary middle (.cell tailAddress)).ip=124 := tailTarget
  have tailDx : (printListTailState tailAuxiliary middle (.cell tailAddress)).regs .dx=registers.dx :=
    (tailPost.registers .dx (by decide) (by decide) (by decide)).trans
      (congrArg PrintRegisters.dx head.pair)
  have tailObserved : BiosExecutionUntil
      (fun current => ((printListTailState tailAuxiliary middle (.cell tailAddress)).regs .sp).toNat<(current.regs .sp).toNat)
      closeCount (printListTailState tailAuxiliary middle (.cell tailAddress)) out between after tailEvents := by
    simpa only [tailStack] using afterTail
  obtain ⟨tailReturn,tailEventsSound,tailHeap,tailActualCpu,tailActualBios⟩ :=
    tailIH (printListTailState tailAuxiliary middle (.cell tailAddress)) between tailResources
      tailEntry tailSource tailBound tailPost.character tailDx closeCount out after tailEvents tailObserved
  have headSound := headBios
  rw [headEventsSound] at headSound
  have tailSound := tailActualBios
  rw [tailEventsSound] at tailSound
  have completed := print_list_cons_completion resources headSound head headHeap tailBound headMinimum
    headBudget tailBudget tailAuxiliary tailSound tailReturn
  have eventsSound : events=
      (consListRequests context (readByteReg origin .al) headRequests tailRequests).map BiosEvent.teletype := by
    rw [eventPartition,headEventsSound,tailEventsSound]
    simp only [consListRequests,List.map_append,List.append_assoc]
  exact ⟨by simpa only [readAl] using completed.2.2.1,by simpa only [readAl] using eventsSound,
    completed.2.2.2,bios_until_steps observed,bios_until_raw observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_list_cons_observed_first_return
