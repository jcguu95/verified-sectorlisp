import SectorLisp.X86.TokenDecisionCallerStage
import SectorLisp.X86.GetTokenDecision

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- All actual105 token decision branches before a READ caller marker.
Old AL/new DL determine the two/four/six CPU comparisons and88/118 target;
SP guards establish every consumed step without an endpoint118 assumption.
The complete read-only branch post and SAME remaining trace are outputs. -/
theorem get_token_caller_until_decision {count : Nat} {original st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=105) (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (getObjectScanOrCaller original) count st out world after events) :
    ∃ remaining : Nat, count=tokenDecisionCount (readByteReg st .al)+remaining ∧
      BiosExecutionPrefix (getObjectScanOrCaller original) (tokenDecisionCount (readByteReg st .al))
        st (tokenDecisionState st) world world [] ∧
      BiosExecutionUntil (getObjectScanOrCaller original) remaining (tokenDecisionState st) out world after events ∧
      RuntimeCodeLoaded (tokenDecisionState st) ∧ TokenDecisionPost st (tokenDecisionState st) := by
  obtain ⟨oneCount,oneEqual,onePrefix,oneTail,oneCode,onePost⟩ :=
    token_stage_caller_until (depth := 2) .space code entry (by decide) stack run
  have full := get_token_decision_execution code entry world
  by_cases space : (readByteReg st .al).toNat≤32
  · refine ⟨oneCount,?_,?_,?_,full.2.2.1,full.2.2.2.1⟩
    · simpa only [tokenDecisionCount,if_pos space] using oneEqual
    · simpa only [tokenDecisionCount,tokenDecisionState,if_pos space,tokenDecisionOne] using onePrefix
    · simpa only [tokenDecisionState,if_pos space,tokenDecisionOne] using oneTail
  · have oneIp : (tokenStageJump .space st).ip=109 := by
      simpa [tokenStageTarget,tokenStageTest,space] using onePost.entry
    obtain ⟨twoCount,twoEqual,twoPrefix,twoTail,twoCode,twoPost⟩ :=
      token_stage_caller_until (depth := 2) .paren oneCode oneIp (by decide)
        ((congrFun onePost.registers .sp).trans stack) oneTail
    have oneAl : readByteReg (tokenStageJump .space st) .al=readByteReg st .al := by
      unfold readByteReg
      rw [onePost.registers]
    by_cases paren : (readByteReg st .al).toNat≤41
    · refine ⟨twoCount,?_,?_,?_,full.2.2.1,full.2.2.2.1⟩
      · simp only [tokenDecisionCount,if_neg space,if_pos paren]
        omega
      · simpa only [tokenDecisionCount,tokenDecisionState,if_neg space,if_pos paren,tokenDecisionTwo,tokenDecisionOne,List.nil_append]
          using bios_prefix_append onePrefix twoPrefix
      · simpa only [tokenDecisionState,if_neg space,if_pos paren,tokenDecisionTwo,tokenDecisionOne] using twoTail
    · have twoIp : (tokenStageJump .paren (tokenStageJump .space st)).ip=113 := by
        simpa [tokenStageTarget,tokenStageTest,oneAl,paren] using twoPost.entry
      obtain ⟨remaining,threeEqual,threePrefix,tail,threeCode,threePost⟩ :=
        token_stage_caller_until (depth := 2) .lookahead twoCode twoIp (by decide)
          ((congrFun twoPost.registers .sp).trans ((congrFun onePost.registers .sp).trans stack)) twoTail
      refine ⟨remaining,?_,?_,?_,full.2.2.1,full.2.2.2.1⟩
      · simp only [tokenDecisionCount,if_neg space,if_neg paren]
        omega
      · simpa only [tokenDecisionCount,tokenDecisionState,if_neg space,if_neg paren,tokenDecisionThree,tokenDecisionTwo,tokenDecisionOne,List.nil_append]
          using bios_prefix_append onePrefix (bios_prefix_append twoPrefix threePrefix)
      · simpa only [tokenDecisionState,if_neg space,if_neg paren,tokenDecisionThree,tokenDecisionTwo,tokenDecisionOne] using tail

end SectorLisp.X86
#print axioms SectorLisp.X86.get_token_caller_until_decision
