import SectorLisp.X86.PrintArgumentsReturnPost
import SectorLisp.X86.PrintMachineForward

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- Complete actual PRINT159 for a zero original argument marker: four
entry instructions, real CR/LF service and the finite object printer.
Machine children and firmware outcomes are derived, not supplied endpoints. -/
theorem print_arguments_cr_execution (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {pointer : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    {reserve : Nat} {before : State} {world : BiosWorld}
    (meaning : PrintObjectBudget context semantic names pointer
      (putCharacter registers (BitVec.ofNat 8 13)) outRegisters requests reserve)
    (resources : PrintMachineResources context semantic names reserve before)
    (entry : before.ip=159) (zero : before.regs .si=0)
    (source : before.regs .di=encodePtr pointer) (bound : PtrInHeap semantic.data.next pointer)
    (pair : printRegistersOf before=registers) (auxiliary : Bool) :
    ∃ count out after,
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after
        ((characterRequests context (BitVec.ofNat 8 13)++requests).map BiosEvent.teletype) ∧
      PrintArgumentsReturnPost context reserve outRegisters
        (characterRequests context (BitVec.ofNat 8 13)++requests) before out world after ∧
      MachineHeap out semantic.data.heap semantic.data.next := by
  have initial := print_arguments_cr_entry_execution resources.code entry zero auxiliary world
  have state := print_arguments_cr_entry_resources resources entry zero auxiliary world
  have crResources := state.2
  have crPost := state.1
  have minimum := print_object_budget_lower meaning
  have lower : 520≤((printArgumentsCrEntry auxiliary before).regs .sp).toNat := by
    have budget := crResources.lower
    omega
  obtain ⟨firmware⟩ := (print_firmware_name_supply environment auxiliary).provide
    (printArgumentsCrEntry auxiliary before) world crResources.code crPost.entry
    crResources.cs crResources.ss lower crResources.upper
  obtain ⟨characterCount,middle,between,characterCpu,characterBios,characterPost⟩ :=
    print_put_character_execution crResources.code crPost.entry crResources.cs crResources.ss
      lower crResources.upper crResources.context firmware
  have middleResources := print_character_resources crResources minimum characterPost
  have middleSource : middle.regs .si=encodePtr pointer :=
    (characterPost.registers .si (by decide) (by decide) (by decide)).trans
      (crPost.source.trans source)
  have middlePair : printRegistersOf middle=putCharacter registers (BitVec.ofNat 8 13) := by
    rw [characterPost.pair,crPost.character]
    apply put_character_same_dx (BitVec.ofNat 8 13)
    exact (crPost.registers .dx (by decide) (by decide) (by decide)).trans
      (congrArg PrintRegisters.dx pair)
  obtain ⟨objectCount,out,after,objectBios,objectPost,heap⟩ :=
    print_object_machine_forward environment meaning middle between middleResources
      characterPost.entry middleSource bound middlePair
  have returned := print_character_object_return crResources.ss crResources.upper minimum characterPost objectPost
  have finalPost : PrintArgumentsReturnPost context reserve outRegisters
      (characterRequests context (BitVec.ofNat 8 13)++requests) before out world after := by
    apply print_arguments_cr_return crPost
    simpa only [crPost.character] using returned
  have printerBios : BiosExecution ((1+characterCount)+objectCount)
      (printArgumentsCrEntry auxiliary before) out world after
      ((characterRequests context (BitVec.ofNat 8 13)++requests).map BiosEvent.teletype) := by
    simpa only [crPost.character,List.map_append] using bios_execution_append characterBios objectBios
  have fullBios : BiosExecution (4+((1+characterCount)+objectCount)) before out world after
      ((characterRequests context (BitVec.ofNat 8 13)++requests).map BiosEvent.teletype) := by
    simpa only [List.nil_append] using bios_execution_append initial.2.1 printerBios
  exact ⟨4+((1+characterCount)+objectCount),out,after,bios_execution_steps fullBios,fullBios,finalPost,heap⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_arguments_cr_execution
