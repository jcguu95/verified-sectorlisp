import SectorLisp.X86.TokenDecisionStageUntil
import SectorLisp.X86.GetTokenDecision

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- First-stop105 execution must take exactly its actual two/four/six instruction
comparison prefix. The old AL and new DL determine the resulting88/118
state; all remaining first-stop execution and events are retained. No chosen
branch flags, token result or successful decision run is assumed. -/
theorem get_token_until_decision {halt : State → Prop} {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=105) (stop : out.ip=118)
    (run : BiosExecutionUntil halt count st out world after events) :
    ∃ remaining, count=tokenDecisionCount (readByteReg st .al)+remaining ∧
      BiosExecutionUntil halt remaining (tokenDecisionState st) out world after events ∧
      RuntimeCodeLoaded (tokenDecisionState st) ∧ TokenDecisionPost st (tokenDecisionState st) := by
  obtain ⟨oneCount,oneEqual,oneTail,oneCode,onePost⟩ := token_stage_until .space code entry stop run
  have full := get_token_decision_execution code entry world
  by_cases space : (readByteReg st .al).toNat≤32
  · refine ⟨oneCount,?_,?_,full.2.2.1,full.2.2.2.1⟩
    · simpa only [tokenDecisionCount,if_pos space] using oneEqual
    · simpa only [tokenDecisionState,if_pos space,tokenDecisionOne] using oneTail
  · have oneIp : (tokenStageJump .space st).ip=109 := by
      simpa [tokenStageTarget,tokenStageTest,space] using onePost.entry
    obtain ⟨twoCount,twoEqual,twoTail,twoCode,twoPost⟩ := token_stage_until .paren oneCode oneIp stop oneTail
    have oneAl : readByteReg (tokenStageJump .space st) .al=readByteReg st .al := by
      unfold readByteReg
      rw [onePost.registers]
    by_cases paren : (readByteReg st .al).toNat≤41
    · refine ⟨twoCount,?_,?_,full.2.2.1,full.2.2.2.1⟩
      · simp only [tokenDecisionCount,if_neg space,if_pos paren]
        omega
      · simpa only [tokenDecisionState,if_neg space,if_pos paren,tokenDecisionTwo,tokenDecisionOne] using twoTail
    · have twoIp : (tokenStageJump .paren (tokenStageJump .space st)).ip=113 := by
        simpa [tokenStageTarget,tokenStageTest,oneAl,paren] using twoPost.entry
      obtain ⟨remaining,threeEqual,tail,threeCode,threePost⟩ := token_stage_until .lookahead twoCode twoIp stop twoTail
      refine ⟨remaining,?_,?_,full.2.2.1,full.2.2.2.1⟩
      · simp only [tokenDecisionCount,if_neg space,if_neg paren]
        omega
      · simpa only [tokenDecisionState,if_neg space,if_neg paren,tokenDecisionThree,tokenDecisionTwo,tokenDecisionOne] using tail

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_until_decision
