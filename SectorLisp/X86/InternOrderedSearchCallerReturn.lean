import SectorLisp.X86.InternCandidateCallerCases
import SectorLisp.X86.InternSearchFrames

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

structure InternSearchCallerInput (original current : State) (scratch : Nat) (token : List Byte) : Prop where
  saved : loadWord current .ss (current.regs .sp)=BitVec.ofNat 16 scratch
  counter : current.regs .bp=BitVec.ofNat 16 (token.length+1)
  segments : current.segments .es=current.segments .ds
  direction : current.flags.direction=false
  zero : readByteReg current .bh=0
  stack : current.regs .sp=original.regs .sp-2

/-- Search frames transport initial representation/ABI words only;
status flags and volatile AX/CX/SI/DI are allowed to vary between candidates. -/
theorem intern_search_caller_input {base current original : State} {scratch : Nat} {token : List Byte}
    (frame : InternSearchFrame base current)
    (saved : loadWord base .ss (base.regs .sp)=BitVec.ofNat 16 scratch)
    (counter : base.regs .bp=BitVec.ofNat 16 (token.length+1))
    (es : base.segments .es=base.segments .ds) (forward : base.flags.direction=false)
    (zero : readByteReg base .bh=0) (stack : base.regs .sp=original.regs .sp-2) :
    InternSearchCallerInput original current scratch token := by
  have currentStack := frame.registers .sp (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_,(frame.registers .bp (by decide) (by decide) (by decide) (by decide)).trans counter,
    ?_,frame.direction.trans forward,?_,currentStack.trans stack⟩
  · simpa [loadWord,currentStack,frame.memory,frame.segments] using saved
  · rw [frame.segments]
    exact es
  · simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [frame.registers .bx (by decide) (by decide) (by decide) (by decide)]
    exact zero

/-- Any arbitrary finite actual first-return execution searching a represented
ordered table with an existing name returns its first matching record and
original caller. Each rejected prefix and remaining execution are extracted
from that very run. Duplicate names are allowed; no selected total step
budget, successful machine result or recursive machine oracle is a premise. -/
theorem intern_ordered_search_caller_return {base original : State} {scratch start finish result : Nat}
    {token : List Byte} {records : List (Nat × List Byte)}
    (tokenRep : ScratchTokenRep base scratch token) (scan : SymbolScanRep base start records finish)
    (found : firstInitialName token records=some result)
    (saved : loadWord base .ss (base.regs .sp)=BitVec.ofNat 16 scratch)
    (counter : base.regs .bp=BitVec.ofNat 16 (token.length+1)) (countBound : token.length+1<65536)
    (es : base.segments .es=base.segments .ds) (forward : base.flags.direction=false)
    (code : RuntimeCodeLoaded base) (zero : readByteReg base .bh=0)
    (stack : base.regs .sp=original.regs .sp-2) :
    ∀ {current out : State} {count : Nat} {world after : BiosWorld} {events : List BiosEvent},
      InternSearchFrame base current → current.ip=197 → current.regs .di=BitVec.ofNat 16 start →
      BiosExecutionUntil (internCallerBoundary original) count current out world after events →
      InternCandidateMatchedPost base out scratch result ∧ world=after ∧ events=[] := by
  revert scan found
  induction records generalizing start with
  | nil =>
    intro scan found
    simp [firstInitialName] at found
  | cons head rest ih =>
    intro scan found
    rcases head with ⟨offset,name⟩
    have parsed : offset=start ∧ initialSymbolChain (start+name.length+1) rest finish=true := by
      simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using scan.chain
    have represented := scan.names offset name (by simp)
    by_cases equal : name=token
    · have chosen : offset=result := by simpa only [firstInitialName,if_pos equal,Option.some.injEq] using found
      subst name
      intro current out count world after events frame entry destination run
      have input := intern_search_caller_input frame saved counter es forward zero stack
      obtain ⟨actualCost,post,worldSame,eventSame⟩ := intern_candidate_matched_caller_return
        (intern_search_token tokenRep frame) (intern_search_name represented.1 frame) represented.2
        input.saved (by rw [parsed.1]; exact destination) input.counter input.segments input.direction
        (intern_search_code code frame) entry input.zero input.stack run
      exact ⟨by simpa only [chosen] using intern_search_matched_post frame post,worldSame,eventSame⟩
    · have later : firstInitialName token rest=some result := by
        simpa only [firstInitialName,if_neg equal] using found
      have tailScan : SymbolScanRep base (start+name.length+1) rest finish := by
        refine ⟨parsed.2,?_,scan.terminal,scan.bounded⟩
        intro symbol spelling member
        exact scan.names symbol spelling (List.mem_cons_of_mem _ member)
      intro current out count world after events frame entry destination run
      have input := intern_search_caller_input frame saved counter es forward zero stack
      obtain ⟨matchedBytes,next,remaining,prefixBound,cursorBound,actualCost,actualPrefix,tail,rejectPost⟩ :=
        intern_candidate_rejected_caller_prefix (intern_search_token tokenRep frame)
          (intern_search_name represented.1 frame) represented.2 (Ne.symm equal) input.saved
          (by rw [parsed.1]; exact destination) input.counter input.segments input.direction countBound
          (intern_search_code code frame) entry input.zero input.stack run
      have nextFrame := intern_search_skip_frame frame rejectPost
      have nextDestination : next.regs .di=BitVec.ofNat 16 (start+name.length+1) := by
        simpa only [parsed.1] using rejectPost.destination
      exact ih tailScan later nextFrame rejectPost.entry nextDestination tail

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_search_caller_input
#print axioms SectorLisp.X86.intern_ordered_search_caller_return
