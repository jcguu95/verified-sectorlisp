import SectorLisp.X86.PrintMachineGoals
import SectorLisp.X86.BiosExecutionPrefix

namespace SectorLisp.X86

open AssemblyPrinter

/-- The backward object goal quantifies over every actual first operational
return from each resource-valid170 entry. Expected registers/events come from
the finite semantic derivation; machine completion and a child output are
never included in the initial resource predicate. -/
def PrintObjectObservedGoal (context : PrintContext) (semantic : AssemblyLisp.EvalState)
    (names : SymbolNames) (pointer : Ptr) (registers outRegisters : PrintRegisters)
    (requests : List TeletypeRequest) (reserve : Nat) : Prop :=
  ∀ (before : State) (world : BiosWorld), PrintMachineResources context semantic names reserve before →
    before.ip=170 → before.regs .si=encodePtr pointer → PtrInHeap semantic.data.next pointer →
    printRegistersOf before=registers →
    ∀ (count : Nat) (out : State) (after : BiosWorld) (events : List BiosEvent),
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after events →
      PrintReturnPost context reserve outRegisters requests before out world after ∧
      events=requests.map BiosEvent.teletype ∧ MachineHeap out semantic.data.heap semantic.data.next ∧
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events

/-- The corresponding list124 goal uses the actual marker AL and initial DX,
and quantifies over that entry's actual first operational return. The mutual
semantic induction must prove these goals rather than assume a selected run. -/
def PrintListObservedGoal (context : PrintContext) (semantic : AssemblyLisp.EvalState)
    (names : SymbolNames) (address : Nat) (marker : Byte) (registers outRegisters : PrintRegisters)
    (requests : List TeletypeRequest) (reserve : Nat) : Prop :=
  ∀ (before : State) (world : BiosWorld), PrintMachineResources context semantic names reserve before →
    before.ip=124 → before.regs .si=encodeCell address → PtrInHeap semantic.data.next (.cell address) →
    readByteReg before .al=marker → before.regs .dx=registers.dx →
    ∀ (count : Nat) (out : State) (after : BiosWorld) (events : List BiosEvent),
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before out world after events →
      PrintReturnPost context reserve outRegisters requests before out world after ∧
      events=requests.map BiosEvent.teletype ∧ MachineHeap out semantic.data.heap semantic.data.next ∧
      ArchitectureCore.Steps count before out ∧ BiosExecution count before out world after events

end SectorLisp.X86

#print axioms SectorLisp.X86.PrintObjectObservedGoal
#print axioms SectorLisp.X86.PrintListObservedGoal
