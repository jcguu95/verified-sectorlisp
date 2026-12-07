import SectorLisp.X86.ReaderMachineEnvironment
import SectorLisp.X86.ReaderSpareBytes
import SectorLisp.X86.BiosExecutionUntil
import SectorLisp.AssemblyReaderNameSpace

namespace SectorLisp.X86

/-- Uniform GetList288 observed-return induction motive. Initial whole
resources, spare bytes and typed entry are followed by unrestricted actual
counts, endpoints, BIOS worlds and events. Full reader post, final spare and
exact effects are conclusions. General list backward is the remaining mutual
reader duty, not a selected child completion/endpoint/count resource oracle. -/
def ReaderListObservedGoal (input output : AssemblyReader.ReaderState)
    (limit budget : Nat) (value : Ptr) (events : List BiosEvent) : Prop :=
  ∀ (before : State) (world : BiosWorld),
    AssemblyReader.ReaderWholeResources input output (before.regs .sp).toNat budget limit →
    ReaderSpareBytes before input.finish limit → ReaderMachineEntry input before world 288 →
    ∀ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual world next actualEvents →
      ReaderProcedurePost input output before actual next value ∧
      ReaderSpareBytes actual output.finish limit ∧
      actualEvents=events ∧ next=output.eval.world ∧
      ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual world next actualEvents

end SectorLisp.X86

#print axioms SectorLisp.X86.ReaderListObservedGoal
