import SectorLisp.X86.PrintArgumentsNonempty
import SectorLisp.X86.PrintArgumentsCrExecution
import SectorLisp.AssemblyPrintArgumentsBudget

namespace SectorLisp.X86

open AssemblyPrinter

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

/-- Both actual PRINT159 branches realize finite argument-print semantics
under its concrete resource annotation and the independent firmware ABI. -/
theorem print_arguments_machine_forward (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {arguments first : Ptr} {registers outRegisters : PrintRegisters}
    {requests : List TeletypeRequest} {reserve : Nat} {before : State} {world : BiosWorld}
    (meaning : PrintArgumentsBudget context semantic names arguments first registers outRegisters requests reserve)
    (resources : PrintMachineResources context semantic names reserve before)
    (entry : before.ip=159) (marker : before.regs .si=encodePtr arguments)
    (source : before.regs .di=encodePtr first)
    (argumentsBound : PtrInHeap semantic.data.next arguments) (firstBound : PtrInHeap semantic.data.next first)
    (pair : printRegistersOf before=registers) (auxiliary : Bool) :
    ∃ count out after,
      ArchitectureCore.Steps count before out ∧
      BiosExecution count before out world after (requests.map BiosEvent.teletype) ∧
      PrintArgumentsReturnPost context reserve outRegisters requests before out world after ∧
      MachineHeap out semantic.data.heap semantic.data.next := by
  cases meaning with
  | empty object =>
    have zero : before.regs .si=0 := marker
    exact print_arguments_cr_execution environment object resources entry zero source firstBound pair auxiliary
  | nonempty nonzero object =>
    have rawNonzero : before.regs .si ≠ 0 := by
      intro zero
      have same : encodePtr arguments=encodePtr (.atom 0) := marker.symm.trans zero
      exact nonzero (encodePtr_injective resources.heap.capacity argumentsBound (by change 0 < 32768; decide) same)
    exact print_arguments_nonempty_execution environment object resources entry rawNonzero source firstBound pair auxiliary

/-- Every old finite argument-printer derivation has a budget realizing
the actual machine entry, including zero-marker and nonzero-marker cases. -/
theorem print_finite_arguments_machine_forward (environment : PrintFirmwareEnvironment)
    {context : PrintContext} {semantic : AssemblyLisp.EvalState} {names : SymbolNames}
    {arguments first : Ptr} {registers outRegisters : PrintRegisters} {requests : List TeletypeRequest}
    (meaning : PrintArguments context semantic names arguments first registers outRegisters requests) :
    ∃ reserve, PrintArgumentsBudget context semantic names arguments first registers outRegisters requests reserve ∧
      ∀ (before : State) (world : BiosWorld), PrintMachineResources context semantic names reserve before →
        before.ip=159 → before.regs .si=encodePtr arguments → before.regs .di=encodePtr first →
        PtrInHeap semantic.data.next arguments → PtrInHeap semantic.data.next first → printRegistersOf before=registers →
        ∃ count out after, BiosExecution count before out world after (requests.map BiosEvent.teletype) ∧
          PrintArgumentsReturnPost context reserve outRegisters requests before out world after ∧
          MachineHeap out semantic.data.heap semantic.data.next := by
  obtain ⟨reserve,budget⟩ := print_arguments_has_budget meaning
  refine ⟨reserve,budget,?_⟩
  intro before world resources entry marker source argumentsBound firstBound pair
  obtain ⟨count,out,after,cpu,bios,post,heap⟩ := print_arguments_machine_forward environment budget resources
    entry marker source argumentsBound firstBound pair false
  exact ⟨count,out,after,bios,post,heap⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_arguments_machine_forward
#print axioms SectorLisp.X86.print_finite_arguments_machine_forward
