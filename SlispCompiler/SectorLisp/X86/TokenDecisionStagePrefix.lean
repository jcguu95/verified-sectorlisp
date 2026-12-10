import SectorLisp.X86.InterpreterCpuPrefix
import SectorLisp.X86.TokenDecisionStages

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Each actual CMP/jump pair is a two-instruction guarded prefix.
Its entry and intermediate IPs discharge the boundary guards; the third
comparison still occupies three bytes but one architecture instruction. -/
theorem token_stage_prefix (stage : TokenDecisionStage) {before : State}
    (code : RuntimeCodeLoaded before)
    (entry : before.ip=BitVec.ofNat 16 (getTokenSiteOffset (tokenStageCompareSite stage))) (world : BiosWorld) :
    BiosExecutionPrefix (fun state => state.ip=118) 2 before (tokenStageJump stage before) world world [] ∧
      RuntimeCodeLoaded (tokenStageJump stage before) ∧ TokenDecisionStagePost stage before (tokenStageJump stage before) := by
  have compareCode : RuntimeCodeLoaded (tokenStageCompare stage before) := by cases stage <;> exact code
  have compareIp : (tokenStageCompare stage before).ip=BitVec.ofNat 16 (getTokenSiteOffset (tokenStageBranchSite stage)) := by
    cases stage <;> change before.ip+_= _ <;> rw [entry] <;> rfl
  have first := get_token_cpu_prefix code (tokenStageCompareSite stage) entry (by cases stage <;> decide) false world
  change BiosExecutionPrefix (fun state => state.ip=118) 1 before (tokenStageCompare stage before) world world [] at first
  have second := get_token_cpu_prefix compareCode (tokenStageBranchSite stage) compareIp (by cases stage <;> decide) false world
  have fixed : RuntimeCore.execute false (getTokenSiteInstruction (tokenStageBranchSite stage))
      (getTokenSiteLength (tokenStageBranchSite stage)) (tokenStageCompare stage before)=tokenStageJump stage before := by
    cases stage <;> rfl
  rw [fixed] at second
  have full := token_stage_execution stage code entry world
  exact ⟨by simpa only [List.nil_append] using bios_prefix_append first second,full.2.2.1,full.2.2.2.1⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.token_stage_prefix
