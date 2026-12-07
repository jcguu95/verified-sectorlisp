import SectorLisp.X86.PrintMachineResources

namespace SectorLisp.X86

open AssemblyPrinter

/-- Full actual object170 realization, with concrete resources and pointer
encoding. This is a theorem conclusion for semantic induction, not part of
the firmware environment or a resource oracle. -/
def PrintObjectMachineGoal (context : PrintContext) (semantic : AssemblyLisp.EvalState) (names : SymbolNames)
    (pointer : Ptr) (registers outRegisters : PrintRegisters) (requests : List TeletypeRequest) (reserve : Nat) : Prop :=
  ∀ (before : State) (world : BiosWorld), PrintMachineResources context semantic names reserve before →
    before.ip=170 → before.regs .si=encodePtr pointer → PtrInHeap semantic.data.next pointer →
    printRegistersOf before=registers →
    ∃ count out after, BiosExecution count before out world after (requests.map BiosEvent.teletype) ∧
      PrintReturnPost context reserve outRegisters requests before out world after ∧
      MachineHeap out semantic.data.heap semantic.data.next

/-- Full actual list124 realization. Initial DX is sufficient because each
list first emits its marker through PutChar. Actual AL must equal that marker;
AX changes remain explicit in the machine and its output pair. -/
def PrintListMachineGoal (context : PrintContext) (semantic : AssemblyLisp.EvalState) (names : SymbolNames)
    (address : Nat) (marker : Byte) (registers outRegisters : PrintRegisters)
    (requests : List TeletypeRequest) (reserve : Nat) : Prop :=
  ∀ (before : State) (world : BiosWorld), PrintMachineResources context semantic names reserve before →
    before.ip=124 → before.regs .si=encodeCell address → PtrInHeap semantic.data.next (.cell address) →
    readByteReg before .al=marker → before.regs .dx=registers.dx →
    ∃ count out after, BiosExecution count before out world after (requests.map BiosEvent.teletype) ∧
      PrintReturnPost context reserve outRegisters requests before out world after ∧
      MachineHeap out semantic.data.heap semantic.data.next

end SectorLisp.X86
