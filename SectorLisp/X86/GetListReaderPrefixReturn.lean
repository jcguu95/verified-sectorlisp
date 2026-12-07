import SectorLisp.X86.GetListReaderSpareBudgetPrefix
import SectorLisp.X86.GetListConsWholeExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The actual GetList scanner prefix restores original SP and every higher
caller word. A proved branch's general reader post therefore returns through
that same original caller word, preserving all segments/control flags/BX.
No CX-preservation requirement is added to allocating list branches. -/
theorem get_list_reader_prefix_return_transport {reader output : AssemblyReader.ReaderState}
    {before middle out : State} {scanWorld after : BiosWorld} {result : TokenScanResult} {value : Ptr}
    (pre : GetListReaderPrefixPost reader before middle scanWorld result)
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

/-- Compose the same actual288 scanner prefix with a proved nonempty295
branch. Semantic head/tail derivations supply exactly the normative cons rule;
actual event concatenation is scanEvents ++ headEvents ++ tailEvents. Full
original caller post and spare suffix are transported without another scan.
Branch correctness remains the explicit induction result until discharged. -/
theorem get_list_reader_prefix_cons_execution {reader headState tailState : AssemblyReader.ReaderState}
    {before middle out : State} {world scanWorld after : BiosWorld} {result : TokenScanResult}
    {head tail : Ptr} {headEvents tailEvents : List BiosEvent} {prefixCount branchCount limit : Nat}
    (observed : scanToken reader.pending [] reader.eval.world.keys=some result) (nonclosing : result.token≠[41])
    (prefixRun : BiosExecution prefixCount before middle world scanWorld
      (AssemblyReader.scanEvents (tokenReaderContext before) reader result))
    (pre : GetListReaderPrefixPost reader before middle scanWorld result)
    (headSemantic : AssemblyReader.ReadObject (tokenReaderContext before) result.token
      (AssemblyReader.scanState (tokenReaderContext before) reader result) headState head headEvents)
    (tailSemantic : AssemblyReader.ReadList (tokenReaderContext before) headState tailState tail tailEvents)
    (branchRun : BiosExecution branchCount middle out scanWorld after (headEvents++tailEvents))
    (post : ReaderProcedurePost (AssemblyReader.scanState (tokenReaderContext before) reader result)
      (AssemblyReader.allocState tailState head tail) middle out after (.cell tailState.eval.data.next))
    (spare : ReaderSpareBytes out (AssemblyReader.allocState tailState head tail).finish limit)
    (upper : (before.regs .sp).toNat+1<32768) :
    ArchitectureCore.Steps (prefixCount+branchCount) before out ∧
      BiosExecution (prefixCount+branchCount) before out world after
        (AssemblyReader.scanEvents (tokenReaderContext before) reader result++headEvents++tailEvents) ∧
      AssemblyReader.ReadList (tokenReaderContext before) reader (AssemblyReader.allocState tailState head tail)
        (.cell tailState.eval.data.next)
        (AssemblyReader.scanEvents (tokenReaderContext before) reader result++headEvents++tailEvents) ∧
      ReaderProcedurePost reader (AssemblyReader.allocState tailState head tail) before out after (.cell tailState.eval.data.next) ∧
      ReaderSpareBytes out (AssemblyReader.allocState tailState head tail).finish limit := by
  have whole : BiosExecution (prefixCount+branchCount) before out world after
      (AssemblyReader.scanEvents (tokenReaderContext before) reader result++headEvents++tailEvents) := by
    simpa only [List.append_assoc] using bios_execution_append prefixRun branchRun
  exact ⟨bios_execution_steps whole,whole,AssemblyReader.ReadList.cons observed nonclosing headSemantic tailSemantic,
    get_list_reader_prefix_return_transport pre post upper,spare⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.get_list_reader_prefix_return_transport
#print axioms SectorLisp.X86.get_list_reader_prefix_cons_execution
