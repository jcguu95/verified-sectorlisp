import SectorLisp.X86.ReaderMachineEnvironment
import SectorLisp.X86.ReaderSpareBytes
import SectorLisp.AssemblyReaderNameSpace

namespace SectorLisp.X86

/-- The desired refinement conclusion, with one actual finite CPU/BIOS run,
exact semantic events, full original-caller post and remaining spare region. -/
def ReaderMachineExecution (input output : AssemblyReader.ReaderState) (before : State)
    (world : BiosWorld) (value : Ptr) (events : List BiosEvent) (limit : Nat) : Prop :=
  ∃ (count : Nat) (out : State) (after : BiosWorld), ArchitectureCore.Steps count before out ∧
    BiosExecution count before out world after events ∧ ReaderProcedurePost input output before out after value ∧
    ReaderSpareBytes out output.finish limit

/-- Induction motive for READ182. A theorem establishing this predicate must
construct the execution for every valid original entry; this is never an
extra environment assumption for the final mutual refinement. -/
def ReadMachineRealizes (input output : AssemblyReader.ReaderState) (value : Ptr)
    (events : List BiosEvent) (budget : Nat) : Prop :=
  ∀ {st : State} {world : BiosWorld} {limit : Nat},
    AssemblyReader.ReaderWholeResources input output (st.regs .sp).toNat budget limit →
    ReaderSpareBytes st input.finish limit → ReaderMachineEntry input st world 182 →
    ReaderMachineExecution input output st world value events limit

/-- Prepared185 induction motive, including the scanner's actual token facts. -/
def ObjectMachineRealizes (token : List Byte) (input output : AssemblyReader.ReaderState)
    (value : Ptr) (events : List BiosEvent) (budget : Nat) : Prop :=
  ∀ {st : State} {world : BiosWorld} {limit : Nat},
    AssemblyReader.ReaderWholeResources input output (st.regs .sp).toNat budget limit →
    ReaderSpareBytes st input.finish limit → ReaderObjectMachineEntry input st world token →
    ReaderMachineExecution input output st world value events limit

/-- GetList288 induction motive. Recursive execution occurs only as a proved
child induction result, not as a resource, BIOS or machine-entry premise. -/
def ListMachineRealizes (input output : AssemblyReader.ReaderState) (value : Ptr)
    (events : List BiosEvent) (budget : Nat) : Prop :=
  ∀ {st : State} {world : BiosWorld} {limit : Nat},
    AssemblyReader.ReaderWholeResources input output (st.regs .sp).toNat budget limit →
    ReaderSpareBytes st input.finish limit → ReaderMachineEntry input st world 288 →
    ReaderMachineExecution input output st world value events limit

end SectorLisp.X86
