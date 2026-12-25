import SectorLisp.X86.PrintObservedGoals
import SectorLisp.X86.PrintHeadExecution
import SectorLisp.X86.PrintListHeadPreludeObserved
import SectorLisp.X86.PrintPutCharacterObserved

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- From ONE actual124 outer trace, derive the real prelude, separator and
first recursive CAR return. Only the all-observed object IH of semantic
induction is used, on resources and a first-return trace derived here. The
original full head post, saved CDR, heap, event/count/world partition and same
remaining outer trace follow; no chosen child endpoint/count is a premise. -/
theorem print_head_observed_segment (environment : PrintFirmwareAssumptions)
    {halt : State → Prop} {ceiling totalCount : Nat}
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {parentReserve headReserve address : Nat} {car cdr : Ptr} {marker : Byte}
    {registers headRegisters : PrintRegisters} {headRequests : List TeletypeRequest}
    {before finalOut : State} {world finalAfter : BiosWorld} {events : List BiosEvent}
    (resources : PrintMachineResources context semantic names parentReserve before)
    (cell : semantic.data.heap address=some (car,cdr)) (entry : before.ip=124)
    (source : before.regs .si=encodeCell address) (readAl : readByteReg before .al=marker)
    (sameDx : before.regs .dx=registers.dx) (headMinimum : 8≤headReserve)
    (budget : headReserve+4≤parentReserve)
    (headIH : PrintObjectObservedGoal context semantic names car (putCharacter registers marker)
      headRegisters headRequests headReserve)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt totalCount before finalOut world finalAfter events) :
    ∃ (headCount remaining : Nat) (headState : State) (headWorld : BiosWorld)
      (headEvents tailEvents : List BiosEvent),
      totalCount=headCount+remaining ∧ events=headEvents++tailEvents ∧
      headEvents=(characterRequests context (readByteReg before .al)++headRequests).map BiosEvent.teletype ∧
      BiosExecutionUntil halt remaining headState finalOut headWorld finalAfter tailEvents ∧
      ArchitectureCore.Steps headCount before headState ∧
      BiosExecution headCount before headState world headWorld headEvents ∧
      PrintListHeadPost context headReserve headRegisters headRequests (encodePtr cdr)
        before headState world headWorld ∧
      MachineHeap headState semantic.data.heap semantic.data.next ∧ PtrInHeap semantic.data.next cdr := by
  have lower : 524≤(before.regs .sp).toNat := by
    have original := resources.lower
    omega
  obtain ⟨afterPreludeCount,preludeCost,afterPrelude,callCode,callHeap,callEntry,callSource,
    savedTail,returnWord,preludeCpu,preludeBios⟩ :=
    print_list_bounded_until_head_prelude resources.heap cell resources.code entry
      resources.cs resources.ss (by omega) resources.upper source resources.bx bounded excluded observed
  have headFrame := print_list_head_registers before
  have firstOffset : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have secondOffset : (before.regs .sp-2-2).toNat=(before.regs .sp-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2) 2 (by rw [firstOffset]; omega)
  have callLower : 520≤((printListHeadCall before).regs .sp).toNat := by
    rw [headFrame.1,secondOffset,firstOffset]
    omega
  have callUpper : ((printListHeadCall before).regs .sp).toNat+1<32768 := by
    rw [headFrame.1,secondOffset,firstOffset]
    have upper := resources.upper
    omega
  have callBound : ((printListHeadCall before).regs .sp).toNat≤ceiling := by
    rw [headFrame.1,secondOffset,firstOffset]
    omega
  have bx := headFrame.2.2.1 .bx (by decide) (by decide)
  have calledContext : PrintContextRep context (printListHeadCall before) := by
    constructor
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using resources.context.page
    · simpa only [readByteReg,byteRegWord,byteRegHigh,bx] using resources.context.color
  obtain ⟨characterCount,afterSeparatorCount,middle,between,separatorEvents,afterSeparatorEvents,
    separatorCost,separatorPartition,characterRun,characterGuarded,afterSeparator,
    separatorEventsSound,separator,separatorCpu,separatorBios,callerWords⟩ :=
    print_put_character_observed_segment callCode callEntry resources.cs resources.ss callLower callUpper
      calledContext environment callBound excluded afterPrelude
  have prepared := print_head_resources resources cell entry source headMinimum budget separator
  have pair : printRegistersOf middle=putCharacter registers marker := by
    rw [prepared.2.2.1,readAl]
    apply put_character_same_dx marker
    exact sameDx
  have middleBound : (middle.regs .sp).toNat≤ceiling := by
    rw [separator.stack]
    exact callBound
  have childEndpoint : (middle.regs .sp).toNat<(finalOut.regs .sp).toNat := by
    have stopped := bios_until_stopped afterSeparator
    have beyond : ceiling<(finalOut.regs .sp).toNat := by
      by_cases within : (finalOut.regs .sp).toNat≤ceiling
      · exact False.elim (excluded finalOut within stopped)
      · omega
    omega
  obtain ⟨childCount,remaining,headState,headWorld,childEvents,tailEvents,
    childCost,childPartition,childRun,childGuarded,remainder⟩ := bios_until_first_cut
      (cut := fun current => (middle.regs .sp).toNat<(current.regs .sp).toNat)
      afterSeparator childEndpoint
  obtain ⟨childPost,childEventsSound,childHeap,childCpu,childBios⟩ :=
    headIH middle between prepared.1 separator.entry prepared.2.1 prepared.2.2.2 pair
      childCount headState headWorld childEvents childRun
  have prefixSound := separatorBios
  rw [separatorEventsSound] at prefixSound
  have childSound := childBios
  rw [childEventsSound] at childSound
  have composed := print_list_head_execution_compose resources.heap cell resources.code entry resources.cs resources.ss
    lower resources.upper source resources.bx headMinimum prefixSound separator childSound childPost
  have sameAl : readByteReg (printListHeadCall before) .al=readByteReg before .al := by
    unfold readByteReg
    simp only [byteRegWord,byteRegHigh]
    rw [headFrame.2.2.1 .ax (by decide) (by decide)]
  have headEventsSound : separatorEvents++childEvents=
      (characterRequests context (readByteReg before .al)++headRequests).map BiosEvent.teletype := by
    rw [separatorEventsSound,childEventsSound,sameAl,List.map_append]
  have actualHead : BiosExecution ((3+(1+characterCount))+childCount) before headState world headWorld
      (separatorEvents++childEvents) := by
    rw [headEventsSound]
    exact composed.2.1
  refine ⟨(3+(1+characterCount))+childCount,remaining,headState,headWorld,
    separatorEvents++childEvents,tailEvents,by omega,?_,headEventsSound,remainder,
    bios_execution_steps actualHead,actualHead,composed.2.2.1,composed.2.2.2.1,
    (resources.heap.children address car cdr cell).2⟩
  rw [separatorPartition,childPartition,List.append_assoc]

end SectorLisp.X86

#print axioms SectorLisp.X86.print_head_observed_segment
