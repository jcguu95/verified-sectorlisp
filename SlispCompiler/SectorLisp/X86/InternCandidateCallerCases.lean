import SectorLisp.X86.InternCandidateCompareResources
import SectorLisp.X86.InternCandidatePreludeCallerPrefix
import SectorLisp.X86.InternMatchCallerReturn
import SectorLisp.X86.InternCandidateSkipCallerPrefix
import SectorLisp.X86.InternCandidate

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- An arbitrary finite first-return execution at a matching candidate197
has the actual setup/comparison/return result. Ten steps are derived from
the observed execution; no matching post or selected ten-step trace is given. -/
theorem intern_candidate_matched_caller_return {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch symbol : Nat} {name : List Byte}
    (token : ScratchTokenRep st scratch name) (candidate : SymbolName st symbol name) (nonempty : name≠[])
    (saved : loadWord st .ss (st.regs .sp)=BitVec.ofNat 16 scratch)
    (destination : st.regs .di=BitVec.ofNat 16 symbol)
    (counter : st.regs .bp=BitVec.ofNat 16 (name.length+1))
    (es : st.segments .es=st.segments .ds) (forward : st.flags.direction=false)
    (code : RuntimeCodeLoaded st) (entry : st.ip=197) (zero : readByteReg st .bh=0)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    count=10 ∧ InternCandidateMatchedPost st out scratch symbol ∧ world=after ∧ events=[] := by
  obtain ⟨remaining,setupCost,setupPrefix,tail,setup⟩ :=
    intern_candidate_prelude_caller_prefix code entry zero stack run
  have ready := intern_candidate_compare_resources token candidate nonempty saved destination counter es forward code setup
  obtain ⟨tailCount,tailPost,worldSame,eventSame⟩ := intern_matching_name_caller_return
    ready.token ready.name ready.source ready.destination ready.candidateWord ready.saved ready.segments ready.counter
      ready.direction ready.code ready.entry (setup.stack.trans stack) tail
  have countTen : count=10 := by omega
  obtain ⟨ignored,existsRun,existsBios,existsPost,all⟩ :=
    intern_candidate_matched_execution token candidate nonempty saved destination counter es forward code entry zero world
  obtain ⟨actualBios,post⟩ := all out (by simpa only [countTen] using bios_until_steps run)
  exact ⟨countTen,post,worldSame,eventSame⟩

/-- A different represented candidate197 yields its real first mismatch
and complete guarded setup/rejection prefix to the next record. The same
arbitrary caller-return tail survives, including the original BIOS events. -/
theorem intern_candidate_rejected_caller_prefix {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent} {scratch symbol : Nat}
    {tokenName candidateName : List Byte}
    (token : ScratchTokenRep st scratch tokenName) (candidate : SymbolName st symbol candidateName)
    (nonempty : candidateName≠[]) (namesDifferent : tokenName≠candidateName)
    (saved : loadWord st .ss (st.regs .sp)=BitVec.ofNat 16 scratch)
    (destination : st.regs .di=BitVec.ofNat 16 symbol)
    (counter : st.regs .bp=BitVec.ofNat 16 (tokenName.length+1))
    (es : st.segments .es=st.segments .ds) (forward : st.flags.direction=false)
    (lengthBound : tokenName.length+1<65536)
    (code : RuntimeCodeLoaded st) (entry : st.ip=197) (zero : readByteReg st .bh=0)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    ∃ (matchedBytes : Nat) (next : State) (remaining : Nat),
      matchedBytes<tokenName.length+1 ∧ matchedBytes≤candidateName.length ∧
      count=11+2*(candidateName.length-matchedBytes+1)+remaining ∧
      BiosExecutionPrefix (internCallerBoundary original) (11+2*(candidateName.length-matchedBytes+1)) st next world world [] ∧
      BiosExecutionUntil (internCallerBoundary original) remaining next out world after events ∧
      InternCandidateSkipPost st next (symbol+candidateName.length+1) := by
  obtain ⟨setupRemaining,setupCost,setupPrefix,tail,setup⟩ :=
    intern_candidate_prelude_caller_prefix code entry zero stack run
  have ready := intern_candidate_compare_resources token candidate nonempty saved destination counter es forward code setup
  obtain ⟨matchedBytes,next,remaining,prefixBound,cursorBound,skipCost,skipPrefix,remainingRun,skipPost⟩ :=
    intern_candidate_skip_caller_prefix ready.token ready.name ready.source ready.destination ready.segments namesDifferent
      lengthBound ready.counter ready.direction ready.code ready.entry (setup.stack.trans stack) tail
  have post : InternCandidateSkipPost st next (symbol+candidateName.length+1) := by
    refine ⟨skipPost.entry,skipPost.destination,skipPost.ax,?_,skipPost.memory.trans setup.memory,
      skipPost.segments.trans setup.segments,skipPost.direction.trans setup.direction,
      skipPost.interrupt.trans setup.interrupt,skipPost.trap.trans setup.trap⟩
    intro reg notDi notAx notSi notCx
    exact (skipPost.registers reg notDi notAx notSi notCx).trans (setup.registers reg notSi notCx notAx)
  refine ⟨matchedBytes,next,remaining,prefixBound,cursorBound,by omega,?_,remainingRun,post⟩
  have cost : 11+2*(candidateName.length-matchedBytes+1)=6+(5+2*(candidateName.length-matchedBytes+1)) := by omega
  rw [cost]
  simpa only [List.nil_append] using bios_prefix_append setupPrefix skipPrefix

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_candidate_matched_caller_return
#print axioms SectorLisp.X86.intern_candidate_rejected_caller_prefix
