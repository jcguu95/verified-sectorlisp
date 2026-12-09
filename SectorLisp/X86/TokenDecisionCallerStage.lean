import SectorLisp.X86.GetObjectCallerDepth
import SectorLisp.X86.GetTokenUntilHeads
import SectorLisp.X86.TokenDecisionStages

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- Extract each real token CMP/jump pair before a READ caller marker.
The third CMP has three bytes but one CPU instruction. Local decoded IPs
and internal SP guards replace endpoint118, retaining the same actual tail,
guarded prefix and complete register/RAM/status branch frame. -/
theorem token_stage_caller_until {depth count : Nat} {original st out : State} {world after : BiosWorld} {events : List BiosEvent}
    (stage : TokenDecisionStage) (code : RuntimeCodeLoaded st)
    (entry : st.ip=BitVec.ofNat 16 (getTokenSiteOffset (tokenStageCompareSite stage)))
    (bounded : depth<65534)
    (stack : st.regs .sp=original.regs .sp-BitVec.ofNat 16 depth) (run : BiosExecutionUntil (getObjectScanOrCaller original) count st out world after events) :
    ∃ remaining : Nat, count=2+remaining ∧
      BiosExecutionPrefix (getObjectScanOrCaller original) 2 st (tokenStageJump stage st) world world [] ∧
      BiosExecutionUntil (getObjectScanOrCaller original) remaining (tokenStageJump stage st) out world after events ∧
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
  have compareStack : (tokenStageCompare stage st).regs .sp=original.regs .sp-BitVec.ofNat 16 depth := by
    cases stage <;> exact stack
  obtain ⟨firstAux,firstCount,firstEqual,firstTail⟩ :=
    get_token_until_cpu_head code (tokenStageCompareSite stage) entry
      (get_object_internal_marker_count entry (by cases stage <;> decide) bounded stack run) run
  rw [compareFixed firstAux] at firstTail
  obtain ⟨secondAux,remaining,secondEqual,tail⟩ :=
    get_token_until_cpu_head compareCode (tokenStageBranchSite stage) compareIp
      (get_object_internal_marker_count compareIp (by cases stage <;> decide) bounded compareStack firstTail) firstTail
  rw [branchFixed secondAux] at tail
  have full := token_stage_execution stage code entry world
  have firstStep : RuntimeCore.Step st (tokenStageCompare stage st) := by
    have primitive : RuntimeCore.Step st (RuntimeCore.execute false
        (getTokenSiteInstruction (tokenStageCompareSite stage)) (getTokenSiteLength (tokenStageCompareSite stage)) st) :=
      ⟨false,get_token_site_step code (tokenStageCompareSite stage) entry false⟩
    simpa only [compareFixed false] using primitive
  have secondStep : RuntimeCore.Step (tokenStageCompare stage st) (tokenStageJump stage st) := by
    have primitive : RuntimeCore.Step (tokenStageCompare stage st) (RuntimeCore.execute false
        (getTokenSiteInstruction (tokenStageBranchSite stage)) (getTokenSiteLength (tokenStageBranchSite stage))
        (tokenStageCompare stage st)) :=
      ⟨false,get_token_site_step compareCode (tokenStageBranchSite stage) compareIp false⟩
    simpa only [branchFixed false] using primitive
  have prefixRun : BiosExecutionPrefix (getObjectScanOrCaller original) 2 st (tokenStageJump stage st) world world [] :=
    .cpu (get_object_internal_marker_active entry (by cases stage <;> decide) bounded stack) firstStep
      (.cpu (get_object_internal_marker_active compareIp (by cases stage <;> decide) bounded compareStack) secondStep (.zero _ _))
  exact ⟨remaining,by omega,prefixRun,tail,full.2.2.1,full.2.2.2.1⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.token_stage_caller_until
