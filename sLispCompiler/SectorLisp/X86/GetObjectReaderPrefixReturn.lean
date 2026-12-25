import SectorLisp.X86.GetObjectReaderPrefix
import SectorLisp.X86.ReaderProcedurePost
import SectorLisp.AssemblyReadResources

namespace SectorLisp.X86

/-- The actual prepared185 prefix passes the whole semantic resource budget
into its object continuation with a smaller allowance. The exact scanner
queue suffix supplies scratch capacity; original SP is restored, not assumed
of a separately chosen continuation state. -/
theorem get_object_reader_prefix_resources {reader output : AssemblyReader.ReaderState}
    {before middle : State} {after : BiosWorld} {result : TokenScanResult} {budget objectBudget : Nat}
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    (resources : AssemblyReader.ReaderResources reader output (before.regs .sp).toNat budget)
    (smaller : objectBudget≤budget) (pre : GetObjectReaderPrefixPost reader before middle after result) :
    AssemblyReader.ReaderResources (AssemblyReader.scanState (tokenReaderContext before) reader result)
      output (middle.regs .sp).toNat objectBudget := by
  simpa only [pre.stack] using AssemblyReader.reader_resources_scan (context := tokenReaderContext before) observed resources smaller

/-- A proved object185 return transports to the original READ182 caller
through the same scanner prefix frame, including its actual saved caller word.
No desired return IP, altered stack value or post-scan memory is supplied. -/
theorem get_object_reader_prefix_return_transport {reader output : AssemblyReader.ReaderState}
    {before middle out : State} {scanWorld after : BiosWorld} {result : TokenScanResult} {value : Ptr}
    (pre : GetObjectReaderPrefixPost reader before middle scanWorld result)
    (post : ReaderProcedurePost (AssemblyReader.scanState (tokenReaderContext before) reader result)
      output middle out after value) (upper : (before.regs .sp).toNat+1<32768) :
    ReaderProcedurePost reader output before out after value := by
  have returnWord : loadWord middle .ss (middle.regs .sp)=loadWord before .ss (before.regs .sp) := by
    rw [pre.stack]
    exact pre.caller (before.regs .sp) (Nat.le_refl _) upper
  have stack : out.regs .sp=before.regs .sp+2 := by rw [post.stack,pre.stack]
  have caller : ∀ offset : Word, (before.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
      loadWord out .ss offset=loadWord before .ss offset := by
    intro offset above bounded
    exact (post.caller offset (by rw [pre.stack]; exact above) bounded).trans (pre.caller offset above bounded)
  exact ⟨post.representation,post.code,post.result,post.resultBound,post.returned.trans returnWord,stack,
    post.segments.trans pre.segments,post.direction.trans pre.direction,post.interrupt.trans pre.interrupt,
    post.trap.trans pre.trap,caller,post.bx.trans pre.bx⟩

/-- Construct a full READ execution by composing a genuine scanner prefix
with a proved object branch. The normative Read.token rule uses exactly these
scan/object events and computed scanner result. Branch correctness remains an
explicit induction hypothesis until the complete mutual proof is discharged. -/
theorem get_object_reader_prefix_branch_execution {reader output : AssemblyReader.ReaderState}
    {before middle out : State} {world scanWorld after : BiosWorld} {result : TokenScanResult}
    {value : Ptr} {objectEvents : List BiosEvent} {prefixCount objectCount : Nat}
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result)
    (prefixRun : BiosExecution prefixCount before middle world scanWorld
      (AssemblyReader.scanEvents (tokenReaderContext before) reader result))
    (pre : GetObjectReaderPrefixPost reader before middle scanWorld result)
    (semantic : AssemblyReader.ReadObject (tokenReaderContext before) result.token
      (AssemblyReader.scanState (tokenReaderContext before) reader result) output value objectEvents)
    (objectRun : BiosExecution objectCount middle out scanWorld after objectEvents)
    (post : ReaderProcedurePost (AssemblyReader.scanState (tokenReaderContext before) reader result)
      output middle out after value) (upper : (before.regs .sp).toNat+1<32768) :
    ArchitectureCore.Steps (prefixCount+objectCount) before out ∧
      BiosExecution (prefixCount+objectCount) before out world after
        (AssemblyReader.scanEvents (tokenReaderContext before) reader result++objectEvents) ∧
      AssemblyReader.Read (tokenReaderContext before) reader output value
        (AssemblyReader.scanEvents (tokenReaderContext before) reader result++objectEvents) ∧
      ReaderProcedurePost reader output before out after value := by
  have whole := bios_execution_append prefixRun objectRun
  exact ⟨bios_execution_steps whole,whole,AssemblyReader.Read.token observed semantic,
    get_object_reader_prefix_return_transport pre post upper⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_object_reader_prefix_resources
#print axioms SectorLisp.X86.get_object_reader_prefix_return_transport
#print axioms SectorLisp.X86.get_object_reader_prefix_branch_execution
