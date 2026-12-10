import SectorLisp.X86.TokenDecisionStagePrefix
import SectorLisp.X86.GetTokenDecision

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Complete actual105 decision is a guarded two/four/six-instruction
prefix ending at88 or118. All earlier interpreter boundaries are checked
from the pinned comparisons/jumps, rather than assumed as a machine result. -/
theorem get_token_decision_guarded_prefix {before : State}
    (code : RuntimeCodeLoaded before) (entry : before.ip=105) (world : BiosWorld) :
    BiosExecutionPrefix (fun state => state.ip=118) (tokenDecisionCount (readByteReg before .al))
      before (tokenDecisionState before) world world [] ∧
      RuntimeCodeLoaded (tokenDecisionState before) ∧ TokenDecisionPost before (tokenDecisionState before) := by
  have full := get_token_decision_execution code entry world
  refine ⟨?_,full.2.2.1,full.2.2.2.1⟩
  have first := token_stage_prefix .space code entry world
  have onePost := first.2.2
  by_cases space : (readByteReg before .al).toNat≤32
  · simpa only [tokenDecisionCount,tokenDecisionState,if_pos space,tokenDecisionOne] using first.1
  · have oneIp : (tokenStageJump .space before).ip=109 := by
      simpa [tokenStageTarget,tokenStageTest,space] using onePost.entry
    have second := token_stage_prefix .paren first.2.1 oneIp world
    have twoPost := second.2.2
    have oneAl : readByteReg (tokenStageJump .space before) .al=readByteReg before .al := by
      unfold readByteReg
      rw [onePost.registers]
    have combined : BiosExecutionPrefix (fun state => state.ip=118) 4 before
        (tokenStageJump .paren (tokenStageJump .space before)) world world [] := by
      simpa only [List.nil_append] using bios_prefix_append first.1 second.1
    by_cases paren : (readByteReg before .al).toNat≤41
    · simpa only [tokenDecisionCount,tokenDecisionState,if_neg space,if_pos paren,tokenDecisionTwo,tokenDecisionOne] using combined
    · have twoIp : (tokenStageJump .paren (tokenStageJump .space before)).ip=113 := by
        simpa [tokenStageTarget,tokenStageTest,oneAl,paren] using twoPost.entry
      have third := token_stage_prefix .lookahead second.2.1 twoIp world
      have combinedThree : BiosExecutionPrefix (fun state => state.ip=118) 6 before
          (tokenStageJump .lookahead (tokenStageJump .paren (tokenStageJump .space before))) world world [] := by
        simpa only [List.nil_append] using bios_prefix_append combined third.1
      simpa only [tokenDecisionCount,tokenDecisionState,if_neg space,if_neg paren,
        tokenDecisionThree,tokenDecisionTwo,tokenDecisionOne] using combinedThree

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_decision_guarded_prefix
