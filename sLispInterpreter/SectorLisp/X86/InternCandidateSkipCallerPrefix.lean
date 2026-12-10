import SectorLisp.X86.InternCompareCallerHead
import SectorLisp.X86.InternMismatchCallerPrefix
import SectorLisp.X86.InternScanNextCallerPrefix
import SectorLisp.X86.InternScanSuffix

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

private theorem skip_caller_cursor_decrement (offset : Nat) (bound : offset+1<65536) :
    BitVec.ofNat 16 (offset+1)-1=BitVec.ofNat 16 offset := by
  change BitVec.ofNat 16 (offset+1)-BitVec.ofNat 16 1=BitVec.ofNat 16 offset
  apply BitVec.eq_of_toNat_eq
  have decrement := word_decrement_toNat (BitVec.ofNat 16 (offset+1)) 1
    (by simp only [BitVec.toNat_ofNat]; omega)
  rw [decrement]
  simp only [BitVec.toNat_ofNat]
  omega

/-- Different represented names derive the first mismatch, its real XOR AF,
and the entire actual prefix to the next candidate197. The prefix is cut
from an arbitrary whole first-return execution; its original remaining
search/return tail, events, and caller/heap frames survive unchanged. -/
theorem intern_candidate_skip_caller_prefix {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch symbol : Nat}
    {tokenName candidateName : List Byte}
    (token : ScratchTokenRep st scratch tokenName) (candidate : SymbolName st symbol candidateName)
    (source : st.regs .si=BitVec.ofNat 16 scratch)
    (destination : st.regs .di=BitVec.ofNat 16 symbol)
    (es : st.segments .es=st.segments .ds) (namesDifferent : tokenName≠candidateName)
    (lengthBound : tokenName.length+1<65536)
    (counter : st.regs .cx=BitVec.ofNat 16 (tokenName.length+1))
    (forward : st.flags.direction=false) (code : RuntimeCodeLoaded st) (entry : st.ip=207)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    ∃ (matchedBytes : Nat) (next : State) (remaining : Nat),
      matchedBytes<tokenName.length+1 ∧ matchedBytes≤candidateName.length ∧
      count=5+2*(candidateName.length-matchedBytes+1)+remaining ∧
      BiosExecutionPrefix (internCallerBoundary original) (5+2*(candidateName.length-matchedBytes+1)) st next world world [] ∧
      BiosExecutionUntil (internCallerBoundary original) remaining next out world after events ∧
      InternCandidateSkipPost st next (symbol+candidateName.length+1) := by
  let compared := FullCore.execute .repeCmpsb 2 st
  obtain ⟨compareRemaining,compareCost,comparePrefix,compareTail,compareEntry,compareStack,compareMemory,compareSegments⟩ :=
    intern_compare_caller_head code entry (intern_caller_saved_stack_active stack) run
  obtain ⟨matchedBytes,ignored,prefixBound,cursorBound,existsRun,existsBios,existsPost,all⟩ :=
    intern_token_mismatch_execution token candidate source destination es namesDifferent lengthBound counter forward code entry world
  obtain ⟨prefixBios,comparePost⟩ := all compared (bios_prefix_steps comparePrefix)
  have compareCode : RuntimeCodeLoaded compared := by
    unfold RuntimeCodeLoaded
    rw [compareMemory,compareSegments]
    exact code
  obtain ⟨auxiliary,prepRemaining,prepCost,prepPrefix,prepTail,prepPost⟩ :=
    intern_mismatch_caller_prefix compareCode compareEntry comparePost.different
      (intern_caller_saved_stack_active (compareStack.trans stack)) compareTail
  let prepared := internMismatchPrep3 auxiliary compared
  have preparedMemory : prepared.memory=st.memory := prepPost.memory.trans comparePost.memory
  have preparedSegments : prepared.segments=st.segments := prepPost.segments.trans comparePost.segments
  have represented : SymbolName prepared symbol candidateName := by
    apply symbolName_frame candidate
    intro i inside
    rw [preparedMemory,preparedSegments]
  have preparedCode : RuntimeCodeLoaded prepared := by
    unfold RuntimeCodeLoaded
    rw [preparedMemory,preparedSegments]
    exact code
  have preparedEs : prepared.segments .es=prepared.segments .ds := by rw [preparedSegments]; exact es
  have preparedDestination : prepared.regs .di=BitVec.ofNat 16 (symbol+matchedBytes) := by
    rw [prepPost.destination,comparePost.destination,destination,BitVec.ofNat_add_ofNat]
    have bound : symbol+matchedBytes+1<65536 := by have nameBound := candidate.bound; omega
    simpa only [Nat.add_assoc] using skip_caller_cursor_decrement (symbol+matchedBytes) bound
  have preparedForward : prepared.flags.direction=false := prepPost.direction.trans (comparePost.direction.trans forward)
  have preparedStack : prepared.regs .sp=original.regs .sp-2 :=
    (prepPost.registers .sp (by decide) (by decide)).trans (compareStack.trans stack)
  have bytes := symbol_name_nul_scan_suffix represented cursorBound preparedDestination preparedEs
  obtain ⟨next,remaining,scanCost,scanPrefix,tail,scanPost⟩ :=
    intern_candidate_scan_caller_prefix (candidateName.length-matchedBytes) bytes preparedCode prepPost.entry
      preparedForward prepPost.accumulator (intern_caller_saved_stack_active preparedStack) prepTail
  have nextDestination : next.regs .di=BitVec.ofNat 16 (symbol+candidateName.length+1) := by
    rw [scanPost.destination,preparedDestination,BitVec.ofNat_add_ofNat]
    congr 1
    omega
  have post : InternCandidateSkipPost st next (symbol+candidateName.length+1) := by
    refine ⟨scanPost.entry,nextDestination,?_,?_,scanPost.memory.trans preparedMemory,
      scanPost.segments.trans preparedSegments,
      scanPost.direction.trans (prepPost.direction.trans comparePost.direction),
      scanPost.interrupt.trans (prepPost.interrupt.trans comparePost.interrupt),
      scanPost.trap.trans (prepPost.trap.trans comparePost.trap)⟩
    · exact (scanPost.registers .ax (by decide)).trans prepPost.ax
    · intro reg notDi notAx notSi notCx
      exact (scanPost.registers reg notDi).trans ((prepPost.registers reg notDi notAx).trans
        (intern_repe_register_frame (st.regs .cx).toNat st reg notSi notDi notCx))
  have firstPrefix : BiosExecutionPrefix (internCallerBoundary original) 4 st prepared world world [] := by
    simpa only [List.nil_append] using bios_prefix_append comparePrefix prepPrefix
  refine ⟨matchedBytes,next,remaining,prefixBound,cursorBound,by omega,?_,tail,post⟩
  have cost : 5+2*(candidateName.length-matchedBytes+1)=4+(2*(candidateName.length-matchedBytes+1)+1) := by omega
  rw [cost]
  simpa only [List.nil_append] using bios_prefix_append firstPrefix scanPrefix

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_candidate_skip_caller_prefix
