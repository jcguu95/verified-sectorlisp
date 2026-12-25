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

/-- One exact list-machine run.  The count is an index of the certificate,
not a caller-selected number: in particular it may depend on the actual
firmware witnesses obtained from `before` and `world`. -/
def PrintListMachineRunCertificate (context : PrintContext) (semantic : AssemblyLisp.EvalState)
    (outRegisters : PrintRegisters) (requests : List TeletypeRequest) (reserve : Nat)
    (before : State) (world : BiosWorld) (count : Nat) (out : State) (after : BiosWorld) : Prop :=
  ArchitectureCore.Steps count before out ∧
    BiosExecution count before out world after (requests.map BiosEvent.teletype) ∧
    PrintReturnPost context reserve outRegisters requests before out world after ∧
    MachineHeap out semantic.data.heap semantic.data.next

/-- One exact object-machine run.  Like the list certificate, its count is
selected after the concrete initial state and BIOS world are known.  Keeping
the count as an index is the first common interface needed to compose atom
and cell executions without erasing a recursively obtained list count. -/
def PrintObjectMachineRunCertificate (context : PrintContext) (semantic : AssemblyLisp.EvalState)
    (outRegisters : PrintRegisters) (requests : List TeletypeRequest) (reserve : Nat)
    (before : State) (world : BiosWorld) (count : Nat) (out : State) (after : BiosWorld) : Prop :=
  ArchitectureCore.Steps count before out ∧
    BiosExecution count before out world after (requests.map BiosEvent.teletype) ∧
    PrintReturnPost context reserve outRegisters requests before out world after ∧
    MachineHeap out semantic.data.heap semantic.data.next

/-- Per-run counted object motive.  Atom runs may retain their dependent name
certificate while cell runs retain the exact list certificate selected after
the three-step cell entry. -/
def PrintObjectMachineCountedGoal (context : PrintContext) (semantic : AssemblyLisp.EvalState)
    (names : SymbolNames) (pointer : Ptr) (registers outRegisters : PrintRegisters)
    (requests : List TeletypeRequest) (reserve : Nat) : Prop :=
  ∀ (before : State) (world : BiosWorld), PrintMachineResources context semantic names reserve before →
    before.ip=170 → before.regs .si=encodePtr pointer → PtrInHeap semantic.data.next pointer →
    printRegistersOf before=registers →
    ∃ count out after,
      PrintObjectMachineRunCertificate context semantic outRegisters requests reserve
        before world count out after

/-- Per-run counted list motive.  Existential placement is essential: a
teletype firmware run selected for a particular `before/world` determines
the exact count, so no state-independent outer count is assumed. -/
def PrintListMachineCountedGoal (context : PrintContext) (semantic : AssemblyLisp.EvalState)
    (names : SymbolNames) (address : Nat) (marker : Byte) (registers outRegisters : PrintRegisters)
    (requests : List TeletypeRequest) (reserve : Nat) : Prop :=
  ∀ (before : State) (world : BiosWorld), PrintMachineResources context semantic names reserve before →
    before.ip=124 → before.regs .si=encodeCell address → PtrInHeap semantic.data.next (.cell address) →
    readByteReg before .al=marker → before.regs .dx=registers.dx →
    ∃ count out after,
      PrintListMachineRunCertificate context semantic outRegisters requests reserve
        before world count out after

end SectorLisp.X86
