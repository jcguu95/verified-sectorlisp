import SectorLisp.X86.TokenScanSemantics

namespace SectorLisp.X86

/-- These are exactly the two decoded continuation sites of the fixed
GetToken decision. The stop case cannot select an arbitrary return address. -/
theorem token_decision_target_cases (old new : Byte) :
    tokenDecisionTarget old new=88 ∨ tokenDecisionTarget old new=118 := by
  by_cases space : old.toNat≤32
  · simp only [tokenDecisionTarget,if_pos space]
    exact Or.inl True.intro
  · by_cases paren : old.toNat≤41
    · simp only [tokenDecisionTarget,if_neg space,if_pos paren]
      exact Or.inr True.intro
    · by_cases more : 41<new.toNat
      · simp only [tokenDecisionTarget,if_neg space,if_neg paren,if_pos more]
        exact Or.inl True.intro
      · simp only [tokenDecisionTarget,if_neg space,if_neg paren,if_neg more]
        exact Or.inr True.intro

theorem token_decision_stop_target {old new : Byte} (stop : tokenDecisionTarget old new≠88) :
    tokenDecisionTarget old new=118 := by
  rcases token_decision_target_cases old new with atLoop | atTerminator
  · exact False.elim (stop atLoop)
  · exact atTerminator

end SectorLisp.X86

#print axioms SectorLisp.X86.token_decision_target_cases
#print axioms SectorLisp.X86.token_decision_stop_target
