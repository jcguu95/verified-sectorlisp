import SectorLisp.X86.GetTokenUntilDispatch
import SectorLisp.X86.TokenDecisionStages

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Extract an actual CMP/jump pair from a first-stop execution. The third CMP
occupies three bytes but still one instruction. The observed remaining
trace, including all firmware events, is retained without replacement. -/
theorem token_stage_until {halt : State → Prop} {count : Nat} {st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (stage : TokenDecisionStage) (code : RuntimeCodeLoaded st)
    (entry : st.ip=BitVec.ofNat 16 (getTokenSiteOffset (tokenStageCompareSite stage)))
    (stop : out.ip=118) (run : BiosExecutionUntil halt count st out world after events) :
    ∃ remaining, count=2+remaining ∧
      BiosExecutionUntil halt remaining (tokenStageJump stage st) out world after events ∧
      RuntimeCodeLoaded (tokenStageJump stage st) ∧ TokenDecisionStagePost stage st (tokenStageJump stage st) := by
  have compareCode : RuntimeCodeLoaded (tokenStageCompare stage st) := by
    cases stage <;> exact code
  have compareIp : (tokenStageCompare stage st).ip=BitVec.ofNat 16 (getTokenSiteOffset (tokenStageBranchSite stage)) := by
    cases stage <;> change st.ip+_= _ <;> rw [entry] <;> rfl
  have compareFixed : ∀ auxiliary, RuntimeCore.execute auxiliary
      (getTokenSiteInstruction (tokenStageCompareSite stage)) (getTokenSiteLength (tokenStageCompareSite stage)) st=
        tokenStageCompare stage st := by
    intro auxiliary
    cases stage <;> rfl
  have branchFixed : ∀ auxiliary, RuntimeCore.execute auxiliary
      (getTokenSiteInstruction (tokenStageBranchSite stage)) (getTokenSiteLength (tokenStageBranchSite stage))
        (tokenStageCompare stage st)=tokenStageJump stage st := by
    intro auxiliary
    cases stage <;> rfl
  obtain ⟨firstAux,firstCount,firstEqual,firstTail⟩ :=
    get_token_until_cpu_head code (tokenStageCompareSite stage) entry
      (token_until_before_stop entry (by cases stage <;> decide) stop run) run
  rw [compareFixed firstAux] at firstTail
  obtain ⟨secondAux,remaining,secondEqual,tail⟩ :=
    get_token_until_cpu_head compareCode (tokenStageBranchSite stage) compareIp
      (token_until_before_stop compareIp (by cases stage <;> decide) stop firstTail) firstTail
  rw [branchFixed secondAux] at tail
  have full := token_stage_execution stage code entry world
  exact ⟨remaining,by omega,tail,full.2.2.1,full.2.2.2.1⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.token_stage_until
