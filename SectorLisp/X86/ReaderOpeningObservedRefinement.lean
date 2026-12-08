import SectorLisp.X86.ReaderListObservedGoal
import SectorLisp.X86.ReaderStrictObjectPrefix
import SectorLisp.X86.ReaderAtomObservedRefinement
import SectorLisp.X86.GetObjectListWholeEntry
import SectorLisp.X86.GetObjectReaderPrefixReturn

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Original finite READ resources and ONE arbitrary original first-return
observation derive the actual opening scanner/return/CMP/JE path to288. The
computed scan is aligned by uniqueness; the actual CALL and scanner suffix
preserve original spare bytes. The current reader, its world/events, complete
caller frame and smaller child whole resources are all outputs. No supplied
segmentation, post-CALL RAM, chosen child count/endpoint or successful post. -/
theorem reader_opening_observed_prefix (firmware : ReaderFirmwareEnvironment)
    {reader output : AssemblyReader.ReaderState} {result : TokenScanResult}
    {before actual : State} {world after : BiosWorld} {count budget listBudget limit : Nat}
    {value : Ptr} {listEvents actualEvents : List BiosEvent}
    (certificate : AssemblyReader.ReadStack readerMachineContext reader output value
      (AssemblyReader.scanEvents readerMachineContext reader result++listEvents) budget)
    (observedScan : scanToken reader.pending [] reader.eval.world.keys=some result)
    (opening : result.token=[40]) (smaller : listBudget≤budget)
    (whole : AssemblyReader.ReaderWholeResources reader output (before.regs .sp).toNat budget limit)
    (spare : ReaderSpareBytes before reader.finish limit) (pre : ReaderMachineEntry reader before world 182)
    (original : BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after actualEvents) :
    ∃ (prefixCount remaining : Nat) (returned child : State) (scanWorld : BiosWorld) (tailEvents : List BiosEvent),
      count=prefixCount+remaining ∧
      actualEvents=AssemblyReader.scanEvents readerMachineContext reader result++tailEvents ∧
      BiosExecutionPrefix (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        prefixCount before child world scanWorld (AssemblyReader.scanEvents readerMachineContext reader result) ∧
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining child actual scanWorld after tailEvents ∧
      GetObjectReaderPrefixPost reader before returned scanWorld result ∧
      GetObjectDispatchPost returned child ∧
      ReaderMachineEntry (AssemblyReader.scanState readerMachineContext reader result) child scanWorld 288 ∧
      AssemblyReader.ReaderWholeResources (AssemblyReader.scanState readerMachineContext reader result)
        output (child.regs .sp).toNat listBudget limit ∧
      ReaderSpareBytes child reader.finish limit ∧ child.regs .sp=before.regs .sp ∧
      scanWorld=(AssemblyReader.scanState readerMachineContext reader result).eval.world := by
  exact reader_strict_opening_observed_prefix firmware certificate observedScan opening smaller whole spare pre original

/-- The actual opening prefix lifts one genuinely uniform list observed IH
to the full READ observed goal. Scanner and list events are joined in their
original order, and both caller frames transport the complete reader return.
List nil/cons backward are still the mutual IH duty. This branch does not
prove general reader backward or full evaluator/GC/fixed-binary refinement;
owner current-only r320 READ entry repair remains needed for Apply integration. -/
theorem reader_opening_stack_observed_goal (firmware : ReaderFirmwareEnvironment)
    {reader output : AssemblyReader.ReaderState} {result : TokenScanResult}
    {limit listBudget : Nat} {value : Ptr} {listEvents : List BiosEvent}
    (observedScan : scanToken reader.pending [] reader.eval.world.keys=some result)
    (opening : result.token=[40])
    (listCertificate : AssemblyReader.ListStack readerMachineContext
      (AssemblyReader.scanState readerMachineContext reader result) output value listEvents listBudget)
    (listObserved : ReaderListObservedGoal (AssemblyReader.scanState readerMachineContext reader result)
      output limit listBudget value listEvents) :
    ReaderReadObservedGoal reader output limit (AssemblyReader.readStackBudget listBudget) value
      (AssemblyReader.scanEvents readerMachineContext reader result++listEvents) := by
  exact reader_strict_opening_stack_observed_goal firmware observedScan opening listCertificate listObserved

end SectorLisp.X86

#print axioms SectorLisp.X86.ReaderListObservedGoal
#print axioms SectorLisp.X86.reader_opening_observed_prefix
#print axioms SectorLisp.X86.reader_opening_stack_observed_goal
