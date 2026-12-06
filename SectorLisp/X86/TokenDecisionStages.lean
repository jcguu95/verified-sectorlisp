import SectorLisp.X86.TokenByteDecision

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

inductive TokenDecisionStage where
  | space | paren | lookahead
  deriving DecidableEq, Repr

def tokenStageCompareSite : TokenDecisionStage → GetTokenSite
  | .space => .spaceAgain | .paren => .paren | .lookahead => .lookParen

def tokenStageBranchSite : TokenDecisionStage → GetTokenSite
  | .space => .loopSpace | .paren => .parenBranch | .lookahead => .loopLook

def tokenStageCondition : TokenDecisionStage → Condition
  | .space | .paren => .belowOrEqual | .lookahead => .above

def tokenStageDisplacement : TokenDecisionStage → Word
  | .space => signedByte 235 | .paren => BitVec.ofNat 16 5 | .lookahead => signedByte 226

def tokenStageTest (stage : TokenDecisionStage) (st : State) : Bool := match stage with
  | .space => decide ((readByteReg st .al).toNat≤32)
  | .paren => decide ((readByteReg st .al).toNat≤41)
  | .lookahead => decide (41<(readByteReg st .dl).toNat)

def tokenStageTarget (stage : TokenDecisionStage) (st : State) : Word := match stage with
  | .space => if tokenStageTest stage st then 88 else 109
  | .paren => if tokenStageTest stage st then 118 else 113
  | .lookahead => if tokenStageTest stage st then 88 else 118

def tokenStageCompare (stage : TokenDecisionStage) (st : State) :=
  RuntimeCore.execute false (getTokenSiteInstruction (tokenStageCompareSite stage))
    (getTokenSiteLength (tokenStageCompareSite stage)) st

def tokenStageJump (stage : TokenDecisionStage) (st : State) :=
  execute (.branch (tokenStageCondition stage) (tokenStageDisplacement stage)) 2 (tokenStageCompare stage st)

private theorem token_stage_branch_frame (st : State) (condition : Condition) (displacement : Word) :
    let out := execute (.branch condition displacement) 2 st
    out.memory=st.memory ∧ out.segments=st.segments ∧ out.regs=st.regs ∧ out.flags=st.flags := by
  by_cases taken : conditionHolds st.flags condition=true <;> simp [execute,setIp,taken]

/-- Only defined CMP flags decide these jumps. The lookahead comparison uses
DL, while the first two comparisons use the old AL returned by PutChar. -/
theorem token_stage_condition (stage : TokenDecisionStage) (st : State) :
    conditionHolds (tokenStageCompare stage st).flags (tokenStageCondition stage)=tokenStageTest stage st := by
  cases stage
  · exact token_byte_cmp_below (readByteReg st .al) (BitVec.ofNat 8 32) st.flags
  · exact token_byte_cmp_below (readByteReg st .al) (BitVec.ofNat 8 41) st.flags
  · exact token_byte_cmp_above (readByteReg st .dl) (BitVec.ofNat 8 41) st.flags

structure TokenDecisionStagePost (stage : TokenDecisionStage) (before out : State) : Prop where
  entry : out.ip=tokenStageTarget stage before
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  registers : out.regs=before.regs
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap

/-- Each actual comparison/jump pair has two CPU instructions. The third
CMP has three bytes, preserving the distinction between bytes and steps.
Every architectural pair has the same result and full read-only frame. -/
theorem token_stage_execution (stage : TokenDecisionStage) {st : State}
    (code : RuntimeCodeLoaded st)
    (entry : st.ip=BitVec.ofNat 16 (getTokenSiteOffset (tokenStageCompareSite stage))) (world : BiosWorld) :
    ArchitectureCore.Steps 2 st (tokenStageJump stage st) ∧ BiosExecution 2 st (tokenStageJump stage st) world world [] ∧
      RuntimeCodeLoaded (tokenStageJump stage st) ∧ TokenDecisionStagePost stage st (tokenStageJump stage st) ∧
      (∀ actual, ArchitectureCore.Steps 2 st actual → actual=tokenStageJump stage st ∧
        BiosExecution 2 st actual world world [] ∧ TokenDecisionStagePost stage st actual) := by
  have compareFrame : (tokenStageCompare stage st).memory=st.memory ∧
      (tokenStageCompare stage st).segments=st.segments ∧ (tokenStageCompare stage st).regs=st.regs := by
    cases stage <;> exact ⟨rfl,rfl,rfl⟩
  have compareCode : RuntimeCodeLoaded (tokenStageCompare stage st) := by
    intro i inside
    rw [compareFrame.1,compareFrame.2.1]
    exact code i inside
  have compareIp : (tokenStageCompare stage st).ip=BitVec.ofNat 16 (getTokenSiteOffset (tokenStageBranchSite stage)) := by
    cases stage <;> change st.ip+_= _ <;> rw [entry] <;> rfl
  have branchFixed : ∀ auxiliary, RuntimeCore.execute auxiliary
      (getTokenSiteInstruction (tokenStageBranchSite stage)) 2 (tokenStageCompare stage st)=tokenStageJump stage st := by
    intro auxiliary
    cases stage <;> rfl
  have compareFixed : ∀ auxiliary, RuntimeCore.execute auxiliary
      (getTokenSiteInstruction (tokenStageCompareSite stage)) (getTokenSiteLength (tokenStageCompareSite stage)) st=tokenStageCompare stage st := by
    intro auxiliary
    cases stage <;> rfl
  have branchLength : getTokenSiteLength (tokenStageBranchSite stage)=2 := by cases stage <;> rfl
  have runtime : RuntimeCore.Steps 2 st (tokenStageJump stage st) :=
    .succ (next := tokenStageCompare stage st)
      ⟨false,by simpa only [compareFixed false] using get_token_site_step code (tokenStageCompareSite stage) entry false⟩
      (.succ ⟨false,by rw [← branchFixed false]; simpa only [branchLength] using get_token_site_step compareCode (tokenStageBranchSite stage) compareIp false⟩ (.zero _))
  have bios := bios_execution_base_steps runtime world
  have branchFrame := token_stage_branch_frame (tokenStageCompare stage st) (tokenStageCondition stage) (tokenStageDisplacement stage)
  have target : (tokenStageJump stage st).ip=tokenStageTarget stage st := by
    unfold tokenStageJump
    simp only [execute]
    rw [token_stage_condition,compareIp]
    cases flag : tokenStageTest stage st <;> cases stage <;>
      simp only [tokenStageTarget,flag,Bool.false_eq_true,if_false,if_true,setIp,
        tokenStageBranchSite,getTokenSiteOffset,tokenStageDisplacement] <;> rfl
  have controls : (tokenStageCompare stage st).flags.direction=st.flags.direction ∧
      (tokenStageCompare stage st).flags.interrupt=st.flags.interrupt ∧
      (tokenStageCompare stage st).flags.trap=st.flags.trap := by cases stage <;> exact ⟨rfl,rfl,rfl⟩
  have post : TokenDecisionStagePost stage st (tokenStageJump stage st) :=
    ⟨target,branchFrame.1.trans compareFrame.1,branchFrame.2.1.trans compareFrame.2.1,
      branchFrame.2.2.1.trans compareFrame.2.2,
      (congrArg (fun f => f.direction) branchFrame.2.2.2).trans controls.1,
      (congrArg (fun f => f.interrupt) branchFrame.2.2.2).trans controls.2.1,
      (congrArg (fun f => f.trap) branchFrame.2.2.2).trans controls.2.2⟩
  have outCode : RuntimeCodeLoaded (tokenStageJump stage st) := by
    intro i inside
    rw [post.memory,post.segments]
    exact code i inside
  refine ⟨ArchitectureCore.base_steps_lift runtime,bios,outCode,post,?_⟩
  intro actual observed
  have same : actual=tokenStageJump stage st := by
    cases observed with
    | succ first tail =>
      obtain ⟨firstAux,same⟩ := get_token_site_actual code (tokenStageCompareSite stage) entry first
      rw [compareFixed firstAux] at same
      cases same
      cases tail with
      | succ second last =>
        obtain ⟨secondAux,same⟩ := get_token_site_actual compareCode (tokenStageBranchSite stage) compareIp second
        simp only [branchLength] at same
        rw [branchFixed secondAux] at same
        cases last
        exact same
  exact ⟨same,by rw [same]; exact bios,by rw [same]; exact post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.token_stage_condition
#print axioms SectorLisp.X86.token_stage_execution
