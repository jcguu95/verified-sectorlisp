import SectorLisp.X86.PrintArgumentsObservedEntry
import SectorLisp.X86.PrintArgumentsMachineForward
import SectorLisp.X86.PrintMachineObserved
import SectorLisp.X86.PrintPutCharacterObserved

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Universal first operational return for the actual PRINT159 wrapper.
The arguments marker and first object are initial encoded SI/DI; exchanged
DI, exact raw result, full caller/frame/heap/events come only from the post. -/
def PrintArgumentsObservedGoal (context : PrintContext) (semantic : AssemblyLisp.EvalState)
    (names : SymbolNames) (arguments first : Ptr) (registers outRegisters : PrintRegisters)
    (requests : List TeletypeRequest) (reserve : Nat) : Prop :=
  ∀ (before : State) (world : BiosWorld), PrintMachineResources context semantic names reserve before →
    before.ip=159 → before.regs .si=encodePtr arguments → before.regs .di=encodePtr first →
    PtrInHeap semantic.data.next arguments → PtrInHeap semantic.data.next first →
    printRegistersOf before=registers →
    ∀ count out after events,
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after events →
      PrintArgumentsReturnPost context reserve outRegisters requests before out world after ∧
      events=requests.map BiosEvent.teletype ∧ MachineHeap out semantic.data.heap semantic.data.next ∧
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events

/-- Nonzero actual marker derives170 from the observed dispatch, and the
same remaining trace discharges the full object theorem on derived resources.
The original159 caller and exchanged DI frame are transported back. -/
theorem print_arguments_nonempty_observed_first_return (environment : PrintFirmwareAssumptions)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    {reserve count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (meaning : PrintObjectBudget context semantic names pointer registers outRegisters requests reserve)
    (resources : PrintMachineResources context semantic names reserve before)
    (entry : before.ip=159) (nonzero : before.regs .si ≠ 0)
    (source : before.regs .di=encodePtr pointer) (bound : PtrInHeap semantic.data.next pointer)
    (pair : printRegistersOf before=registers)
    (observed : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    PrintArgumentsReturnPost context reserve outRegisters requests before out world after ∧
    events=requests.map BiosEvent.teletype ∧ MachineHeap out semantic.data.heap semantic.data.next ∧
    ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨auxiliary,remaining,cost,tail,dispatchCode,dispatchPost,target,prefixCpu,prefixBios⟩ :=
    print_arguments_bounded_until_dispatch resources.code entry (Nat.le_refl _) excluded observed
  have prepared := print_arguments_dispatch_resources resources entry auxiliary world
  have objectEntry : (printArgumentsBranch auxiliary before).ip=170 := by
    simpa only [if_neg nonzero] using target
  have objectObserved : BiosExecutionUntil
      (fun current => ((printArgumentsBranch auxiliary before).regs .sp).toNat<(current.regs .sp).toNat)
      remaining (printArgumentsBranch auxiliary before) out world after events := by
    simpa only [dispatchPost.registers .sp (by decide) (by decide)] using tail
  obtain ⟨post,eventSound,heap,cpu,bios⟩ :=
    print_object_machine_observed environment meaning (printArgumentsBranch auxiliary before) world prepared.1
      objectEntry (dispatchPost.source.trans source) bound (prepared.2.trans pair)
      remaining out after events objectObserved
  exact ⟨print_arguments_dispatch_return dispatchPost post,eventSound,heap,
    bios_until_steps observed,bios_until_raw observed⟩

/-- Zero actual marker derives MOV13/CALL167, then the actual CR/LF service
and object170 return are cut from ONE original first-return trace. Resources,
source and raw pair are derived at each actual successor; no successful
character/object output, selected AF or handler count is an assumption. -/
theorem print_arguments_cr_observed_first_return (environment : PrintFirmwareAssumptions)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    {reserve count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (meaning : PrintObjectBudget context semantic names pointer
      (putCharacter registers (BitVec.ofNat 8 13)) outRegisters requests reserve)
    (resources : PrintMachineResources context semantic names reserve before)
    (entry : before.ip=159) (zero : before.regs .si=0)
    (source : before.regs .di=encodePtr pointer) (bound : PtrInHeap semantic.data.next pointer)
    (pair : printRegistersOf before=registers)
    (observed : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    PrintArgumentsReturnPost context reserve outRegisters
      (characterRequests context (BitVec.ofNat 8 13)++requests) before out world after ∧
    events=(characterRequests context (BitVec.ofNat 8 13)++requests).map BiosEvent.teletype ∧
    MachineHeap out semantic.data.heap semantic.data.next ∧
    ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events := by
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬((before.regs .sp).toNat<(current.regs .sp).toNat) := by
    intro current bounded stopped
    omega
  obtain ⟨auxiliary,printerCount,entryCost,printerTail,entryPost,entryCpu,entryBios⟩ :=
    print_arguments_bounded_until_cr_entry resources.code entry zero (Nat.le_refl _) excluded observed
  have state := print_arguments_cr_entry_resources resources entry zero auxiliary world
  have crResources := state.2
  have crPost := state.1
  have minimum := print_object_budget_lower meaning
  have lower : 520≤((printArgumentsCrEntry auxiliary before).regs .sp).toNat := by
    have budget := crResources.lower
    omega
  have crBound : ((printArgumentsCrEntry auxiliary before).regs .sp).toNat≤(before.regs .sp).toNat := by
    simpa only [crPost.registers .sp (by decide) (by decide) (by decide)] using Nat.le_refl (before.regs .sp).toNat
  obtain ⟨characterCount,objectCount,middle,between,characterEvents,objectEvents,
    characterCost,eventPartition,characterRun,characterGuard,objectTail,characterSound,
    characterPost,characterCpu,characterBios,callerFrame⟩ :=
    print_put_character_observed_segment crResources.code crPost.entry crResources.cs crResources.ss lower
      crResources.upper crResources.context environment crBound excluded printerTail
  have middleResources := print_character_resources crResources minimum characterPost
  have middleSource : middle.regs .si=encodePtr pointer :=
    (characterPost.registers .si (by decide) (by decide) (by decide)).trans
      (crPost.source.trans source)
  have middlePair : printRegistersOf middle=putCharacter registers (BitVec.ofNat 8 13) := by
    rw [characterPost.pair,crPost.character]
    apply put_character_same_dx (BitVec.ofNat 8 13)
    exact (crPost.registers .dx (by decide) (by decide) (by decide)).trans
      (congrArg PrintRegisters.dx pair)
  have objectObserved : BiosExecutionUntil
      (fun current => (middle.regs .sp).toNat<(current.regs .sp).toNat)
      objectCount middle out between after objectEvents := by
    simpa only [characterPost.stack,crPost.registers .sp (by decide) (by decide) (by decide)] using objectTail
  obtain ⟨objectPost,objectSound,heap,objectCpu,objectBios⟩ :=
    print_object_machine_observed environment meaning middle between middleResources characterPost.entry
      middleSource bound middlePair objectCount out after objectEvents objectObserved
  have returned := print_character_object_return crResources.ss crResources.upper minimum characterPost objectPost
  have post : PrintArgumentsReturnPost context reserve outRegisters
      (characterRequests context (BitVec.ofNat 8 13)++requests) before out world after := by
    apply print_arguments_cr_return crPost
    simpa only [crPost.character] using returned
  have eventSound : events=(characterRequests context (BitVec.ofNat 8 13)++requests).map BiosEvent.teletype := by
    rw [eventPartition,characterSound,objectSound]
    simp only [crPost.character,List.map_append]
  exact ⟨post,eventSound,heap,bios_until_steps observed,bios_until_raw observed⟩

/-- Both semantic PRINT159 branches derive their actual marker choice and
apply the complete object/character backward theorems. All recursive printer
IHs were discharged by the object/list mutual induction, not supplied here. -/
theorem print_arguments_machine_observed (environment : PrintFirmwareAssumptions)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {arguments first : Ptr} {registers outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat}
    (meaning : PrintArgumentsBudget context semantic names arguments first registers outRegisters requests reserve) :
    PrintArgumentsObservedGoal context semantic names arguments first registers outRegisters requests reserve := by
  intro before world resources entry marker source argumentsBound firstBound pair count out after events observed
  cases meaning with
  | empty object =>
    have zero : before.regs .si=0 := marker
    exact print_arguments_cr_observed_first_return environment object resources entry zero source firstBound pair observed
  | nonempty nonzero object =>
    have rawNonzero : before.regs .si ≠ 0 := by
      intro zero
      have same : encodePtr arguments=encodePtr (.atom 0) := marker.symm.trans zero
      exact nonzero (encodePtr_injective resources.heap.capacity argumentsBound (by change 0 < 32768; decide) same)
    exact print_arguments_nonempty_observed_first_return environment object resources entry rawNonzero source firstBound pair observed

end SectorLisp.X86

#print axioms SectorLisp.X86.PrintArgumentsObservedGoal
#print axioms SectorLisp.X86.print_arguments_nonempty_observed_first_return
#print axioms SectorLisp.X86.print_arguments_cr_observed_first_return
#print axioms SectorLisp.X86.print_arguments_machine_observed
