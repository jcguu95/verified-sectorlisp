import SectorLisp.X86.PrintListDottedCompletion
import SectorLisp.X86.PrintHeadObserved
import SectorLisp.X86.PrintDottedTailObserved

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Every actual124 non-NIL atom-tail first return derives its real head,
saved-CDR dispatch145/140 and complete actual dotted-tail return. Original
name/resources and the actual head frame derive the successor's readable
name, source and stack. Full original list return/heap/byte/caller/raw-register
posts and semantic events follow from ONE observed run; only the universal
head IH of the eventual mutual induction remains as a recursive premise. -/
theorem print_list_dotted_observed_first_return (environment : PrintFirmwareAssumptions)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {parentReserve headReserve address offset : Nat} {car : Ptr} {marker : Byte} {name : List Byte}
    {initialRegisters headRegisters : PrintRegisters} {headRequests : List TeletypeRequest}
    {origin out : State} {world after : BiosWorld} {count : Nat} {events : List BiosEvent}
    (resources : PrintMachineResources context semantic names parentReserve origin)
    (cell : semantic.data.heap address=some (car,.atom offset)) (entry : origin.ip=124)
    (source : origin.regs .si=encodeCell address) (readAl : readByteReg origin .al=marker)
    (sameDx : origin.regs .dx=initialRegisters.dx) (lookup : names offset=some name) (nonNil : offset ≠ 0)
    (headMinimum : 8≤headReserve) (budget : headReserve+4≤parentReserve)
    (headIH : PrintObjectObservedGoal context semantic names car (putCharacter initialRegisters marker)
      headRegisters headRequests headReserve)
    (observed : BiosExecutionUntil (fun current => (origin.regs .sp).toNat<(current.regs .sp).toNat)
      count origin out world after events) :
    PrintReturnPost context parentReserve (dottedTailRegisters name headRegisters)
      (dottedListRequests context marker headRequests name) origin out world after ∧
    events=(dottedListRequests context marker headRequests name).map BiosEvent.teletype ∧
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
  have stored : loadWord middle .ss (middle.regs .sp)=encodePtr (.atom offset) := by
    rw [head.stack]
    exact head.savedTail
  obtain ⟨tailAuxiliary,dottedCount,tailCost,afterTail,tailCode,actualTailPost,tailTarget,
    tailSource,tailCpu,tailBios⟩ :=
    print_list_bounded_until_typed head.code head.entry middleUpper middleBound excluded
      headHeap.capacity tailBound stored afterHead
  have dispatch := print_tail_resources_execution resources head headHeap tailBound headMinimum budget tailAuxiliary
  have dottedResources := dispatch.2.2.1
  have tailPost := dispatch.2.2.2.1
  have dottedStack := dispatch.2.2.2.2.2.1
  have dottedEntry : (printListTailState tailAuxiliary middle (.atom offset)).ip=140 := by
    simpa only [printListTailTarget,if_neg nonNil] using tailTarget
  have dottedName := dottedResources.symbols offset name lookup
  have dottedLower : 522≤((printListTailState tailAuxiliary middle (.atom offset)).regs .sp).toNat := by
    have lower := dottedResources.lower
    omega
  have separate : offset+name.length<((printListTailState tailAuxiliary middle (.atom offset)).regs .sp).toNat-10 := by
    have extent := dottedName.2
    omega
  have dottedObserved : BiosExecutionUntil
      (fun current => ((printListTailState tailAuxiliary middle (.atom offset)).regs .sp).toNat<(current.regs .sp).toNat)
      dottedCount (printListTailState tailAuxiliary middle (.atom offset)) out between after tailEvents := by
    simpa only [dottedStack] using afterTail
  obtain ⟨dotted,dottedEventsSound,outHeap,dottedCpu,dottedBios⟩ :=
    print_dotted_tail_observed_first_return environment dottedResources.heap dottedResources.code dottedEntry
      dottedResources.cs dottedResources.ss dottedResources.direction dottedLower dottedResources.upper
      dottedResources.context dottedName.1 tailSource separate dottedObserved
  have bytes : ∀ point, PrintBootProtected parentReserve origin point → out.memory point=origin.memory point := by
    intro point protection
    have dottedProtected : PrintDottedBootProtected (printListTailState tailAuxiliary middle (.atom offset)) point := by
      unfold PrintDottedBootProtected
      rw [dottedStack]
      rcases protection with ⟨boot,bound,outside⟩
      refine ⟨boot,bound,?_⟩
      rcases outside with left | right
      · exact Or.inl (by omega)
      · exact Or.inr right
    exact (dotted.bytes point dottedProtected).trans
      (print_tail_bytes_from_head head tailPost budget protection)
  have pair : printRegistersOf out=dottedTailRegisters name headRegisters := by
    rw [dotted.pair]
    unfold dottedTailRegisters
    rw [print_tail_put_character tailPost (BitVec.ofNat 8 249),head.pair]
  have post : PrintReturnPost context parentReserve (dottedTailRegisters name headRegisters)
      (dottedListRequests context (readByteReg origin .al) headRequests name) origin out world after :=
    ⟨dotted.returned.trans (print_list_tail_caller_word head tailPost dottedStack resources.ss resources.upper),
      by rw [dotted.stack,dottedStack],pair,dotted.context,dotted.code,
      dotted.segments.trans (tailPost.segments.trans head.segments),
      dotted.direction.trans (tailPost.direction.trans head.direction),
      dotted.interrupt.trans (tailPost.interrupt.trans head.interrupt),
      dotted.trap.trans (tailPost.trap.trans head.trap),
      fun reg notAx notDx notSi notSp => (dotted.registers reg notAx notDx notSi notSp).trans
        ((tailPost.registers reg notAx notSi notSp).trans (head.registers reg notAx notDx notSi notSp)),
      bytes,dotted.queue.trans head.queue,
      by simpa only [dottedListRequests,head.teletype,List.append_assoc] using dotted.teletype⟩
  have eventsSound : events=
      (dottedListRequests context (readByteReg origin .al) headRequests name).map BiosEvent.teletype := by
    rw [eventPartition,headEventsSound,dottedEventsSound]
    simp only [dottedListRequests,List.map_append,List.append_assoc]
  exact ⟨by simpa only [readAl] using post,by simpa only [readAl] using eventsSound,
    outHeap,bios_until_steps observed,bios_until_raw observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_list_dotted_observed_first_return
