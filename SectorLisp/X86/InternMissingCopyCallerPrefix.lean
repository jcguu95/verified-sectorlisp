import SectorLisp.X86.InternOrderedSearchCallerReturn
import SectorLisp.X86.InternMissingSearch

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- Cut the actual missing-name traversal/setup prefix out of an arbitrary
whole caller-return execution. The resulting REP219 state has the full
original-memory search frame, actual saved pointer/count/candidate, and the
very same remaining caller-return tail. No successful copy or final machine
post is an input premise. Initial append resources are needed by the later
copy-return proof, not by this traversal-prefix extraction. -/
theorem intern_missing_copy_caller_prefix {base original : State} {scratch start finish : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (tokenRep : ScratchTokenRep base scratch token) (scan : SymbolScanRep base start records finish)
    (missing : firstInitialName token records=none)
    (saved : loadWord base .ss (base.regs .sp)=BitVec.ofNat 16 scratch)
    (counter : base.regs .bp=BitVec.ofNat 16 (token.length+1)) (countBound : token.length+1<65536)
    (es : base.segments .es=base.segments .ds) (forward : base.flags.direction=false)
    (code : RuntimeCodeLoaded base) (zero : readByteReg base .bh=0)
    (stack : base.regs .sp=original.regs .sp-2) :
    ∀ {current out : State} {count : Nat} {world after : BiosWorld} {events : List BiosEvent},
      InternSearchFrame base current → current.ip=197 → current.regs .di=BitVec.ofNat 16 start →
      BiosExecutionUntil (internCallerBoundary original) count current out world after events →
      ∃ (prefixCount : Nat) (copyState : State) (remaining : Nat), count=prefixCount+remaining ∧
        BiosExecutionPrefix (internCallerBoundary original) prefixCount current copyState world world [] ∧
        BiosExecutionUntil (internCallerBoundary original) remaining copyState out world after events ∧
        InternMissingCopyEntryPost base copyState scratch finish token := by
  revert scan missing
  induction records generalizing start with
  | nil =>
    intro scan missing
    have atFinish : start=finish := by simpa only [initialSymbolChain,beq_iff_eq] using scan.chain
    intro current out count world after events frame entry destination run
    have input := intern_search_caller_input frame saved counter es forward zero stack
    obtain ⟨remaining,setupCost,setupPrefix,tail,setup⟩ := intern_candidate_prelude_caller_prefix
      (intern_search_code code frame) entry input.zero input.stack run
    let prepared := internCandidateTail4 (internCandidateReload2 current)
    have actualEmpty : current.memory (physical (current.segments .ds) (current.regs .di))=0 := by
      rw [destination,atFinish,frame.memory,frame.segments]
      exact scan.terminal
    have preparedEntry : prepared.ip=219 := by simpa [actualEmpty] using setup.entry
    have copyFrame : InternSearchFrame base prepared := by
      refine ⟨setup.memory.trans frame.memory,setup.segments.trans frame.segments,?_,
        setup.direction.trans frame.direction,setup.interrupt.trans frame.interrupt,setup.trap.trans frame.trap⟩
      intro reg notDi notAx notSi notCx
      exact (setup.registers reg notSi notCx notAx).trans (frame.registers reg notDi notAx notSi notCx)
    have preparedSp : prepared.regs .sp=base.regs .sp :=
      copyFrame.registers .sp (by decide) (by decide) (by decide) (by decide)
    have preparedSaved : loadWord prepared .ss (prepared.regs .sp)=BitVec.ofNat 16 scratch := by
      simpa [loadWord,preparedSp,copyFrame.memory,copyFrame.segments] using saved
    have copyPost : InternMissingCopyEntryPost base prepared scratch finish token := by
      refine ⟨copyFrame,preparedEntry,setup.source.trans input.saved,?_,?_,setup.counter.trans input.counter,preparedSaved⟩
      · simpa only [atFinish] using (setup.registers .di (by decide) (by decide) (by decide)).trans destination
      · simpa only [atFinish] using setup.candidate.trans destination
    exact ⟨6,prepared,remaining,by omega,setupPrefix,tail,copyPost⟩
  | cons head rest ih =>
    intro scan missing
    rcases head with ⟨offset,name⟩
    have parsed : offset=start ∧ initialSymbolChain (start+name.length+1) rest finish=true := by
      simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using scan.chain
    have represented := scan.names offset name (by simp)
    by_cases equal : name=token
    · simp [firstInitialName,equal] at missing
    · have later : firstInitialName token rest=none := by
        simpa only [firstInitialName,if_neg equal] using missing
      have tailScan : SymbolScanRep base (start+name.length+1) rest finish := by
        refine ⟨parsed.2,?_,scan.terminal,scan.bounded⟩
        intro symbol spelling member
        exact scan.names symbol spelling (List.mem_cons_of_mem _ member)
      intro current out count world after events frame entry destination run
      have input := intern_search_caller_input frame saved counter es forward zero stack
      obtain ⟨matchedBytes,next,remaining,prefixBound,cursorBound,rejectCost,rejectPrefix,tail,rejectPost⟩ :=
        intern_candidate_rejected_caller_prefix (intern_search_token tokenRep frame)
          (intern_search_name represented.1 frame) represented.2 (Ne.symm equal) input.saved
          (by rw [parsed.1]; exact destination) input.counter input.segments input.direction countBound
          (intern_search_code code frame) entry input.zero input.stack run
      have nextFrame := intern_search_skip_frame frame rejectPost
      have nextDestination : next.regs .di=BitVec.ofNat 16 (start+name.length+1) := by
        simpa only [parsed.1] using rejectPost.destination
      obtain ⟨tailCount,copyState,rest,tailCost,tailPrefix,copyTail,copyPost⟩ :=
        ih tailScan later nextFrame rejectPost.entry nextDestination tail
      refine ⟨11+2*(name.length-matchedBytes+1)+tailCount,copyState,rest,by omega,?_,copyTail,copyPost⟩
      simpa only [List.nil_append] using bios_prefix_append rejectPrefix tailPrefix

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_missing_copy_caller_prefix
