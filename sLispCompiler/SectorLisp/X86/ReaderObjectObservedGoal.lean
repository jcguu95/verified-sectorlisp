import SectorLisp.X86.ReaderMachineEnvironment
import SectorLisp.X86.ReaderSpareBytes
import SectorLisp.X86.BiosExecutionUntil
import SectorLisp.AssemblyReaderNameSpace

namespace SectorLisp.X86

/-- Uniform observed-return motive for the prepared Object185 continuation.
The already scanned token is part of its typed initial entry. Every actual
first-return observation must give the complete reader post, spare suffix,
exact effects and world. No successful child or chosen endpoint is an input.
This neutral definition is shared by object branch providers and the List
head consumer, allowing the final mutual induction without import cycles. -/
def ReaderObjectObservedGoal (token : List Byte) (input output : AssemblyReader.ReaderState)
    (limit budget : Nat) (value : Ptr) (events : List BiosEvent) : Prop :=
  ∀ (before : State) (world : BiosWorld),
    AssemblyReader.ReaderWholeResources input output (before.regs .sp).toNat budget limit →
    ReaderSpareBytes before input.finish limit → ReaderObjectMachineEntry input before world token →
    ∀ (count : Nat) (actual : State) (next : BiosWorld) (actualEvents : List BiosEvent),
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        count before actual world next actualEvents →
      ReaderProcedurePost input output before actual next value ∧
      ReaderSpareBytes actual output.finish limit ∧
      actualEvents=events ∧ next=output.eval.world ∧
      ArchitectureCore.Steps count before actual ∧
      BiosExecution count before actual world next actualEvents

end SectorLisp.X86

#print axioms SectorLisp.X86.ReaderObjectObservedGoal
