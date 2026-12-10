import SectorLisp.X86.TokenDecisionStages

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def tokenDecisionOne (st : State) := tokenStageJump .space st
def tokenDecisionTwo (st : State) := tokenStageJump .paren (tokenDecisionOne st)
def tokenDecisionThree (st : State) := tokenStageJump .lookahead (tokenDecisionTwo st)
def tokenDecisionState (st : State) :=
  if (readByteReg st .al).toNat≤32 then tokenDecisionOne st
  else if (readByteReg st .al).toNat≤41 then tokenDecisionTwo st else tokenDecisionThree st

structure TokenDecisionPost (before out : State) : Prop where
  entry : out.ip=tokenDecisionTarget (readByteReg before .al) (readByteReg before .dl)
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  registers : out.regs=before.regs
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap

private theorem token_decision_split {n m : Nat} {st out : State}
    (actual : ArchitectureCore.Steps (n+m) st out) :
    ∃ middle, ArchitectureCore.Steps n st middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing st with
  | zero => exact ⟨st,.zero _,by simpa using actual⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) st out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using actual
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,front,back⟩ := ih tail
      exact ⟨middle,.succ first front,back⟩

/-- Complete actual105 decision has a count2/4/6 derived from original AL
before execution. Old AL and new DL determine the target88 or118. No chosen
branch flags, successful token, firmware return or machine IH is assumed.
All traces at that budget have the same state and preserve the full frame. -/
theorem get_token_decision_execution {st : State} (code : RuntimeCodeLoaded st) (entry : st.ip=105) (world : BiosWorld) :
    ArchitectureCore.Steps (tokenDecisionCount (readByteReg st .al)) st (tokenDecisionState st) ∧
      BiosExecution (tokenDecisionCount (readByteReg st .al)) st (tokenDecisionState st) world world [] ∧
      RuntimeCodeLoaded (tokenDecisionState st) ∧ TokenDecisionPost st (tokenDecisionState st) ∧
      (∀ actual, ArchitectureCore.Steps (tokenDecisionCount (readByteReg st .al)) st actual →
        actual=tokenDecisionState st ∧ BiosExecution (tokenDecisionCount (readByteReg st .al)) st actual world world [] ∧
          TokenDecisionPost st actual) := by
  have first := token_stage_execution .space code entry world
  have one := first.2.2.2.1
  by_cases space : (readByteReg st .al).toNat≤32
  · have target : (tokenDecisionOne st).ip=88 := by
      simpa [tokenDecisionOne,tokenDecisionTwo,tokenDecisionThree,tokenStageTarget,tokenStageTest,space] using one.entry
    have post : TokenDecisionPost st (tokenDecisionOne st) :=
      ⟨by simpa [tokenDecisionTarget,space] using target,one.memory,one.segments,one.registers,one.direction,one.interrupt,one.trap⟩
    have run : BiosExecution 2 st (tokenDecisionOne st) world world [] := first.2.1
    have result := And.intro (bios_execution_steps run) (And.intro run (And.intro first.2.2.1 (And.intro post
      (show ∀ actual, ArchitectureCore.Steps 2 st actual → actual=tokenDecisionOne st ∧ BiosExecution 2 st actual world world [] ∧ TokenDecisionPost st actual from by
        intro actual observed
        have same := (first.2.2.2.2 actual observed).1
        exact ⟨same,by rw [same]; exact run,by rw [same]; exact post⟩))))
    simpa only [tokenDecisionOne,tokenDecisionTwo,tokenDecisionThree,tokenDecisionCount,tokenDecisionState,if_pos space] using result
  · have oneIp : (tokenDecisionOne st).ip=109 := by
      simpa [tokenDecisionOne,tokenDecisionTwo,tokenDecisionThree,tokenStageTarget,tokenStageTest,space] using one.entry
    have second := token_stage_execution .paren first.2.2.1 oneIp world
    have two := second.2.2.2.1
    have oneAl : readByteReg (tokenDecisionOne st) .al=readByteReg st .al := by unfold tokenDecisionOne readByteReg; rw [one.registers]
    have combined := bios_execution_append first.2.1 second.2.1
    have runTwo : BiosExecution 4 st (tokenDecisionTwo st) world world [] := by simpa only [tokenDecisionTwo,tokenDecisionOne,List.nil_append] using combined
    have sameTwo : ∀ actual, ArchitectureCore.Steps 4 st actual → actual=tokenDecisionTwo st := by
      intro actual observed
      obtain ⟨middle,front,back⟩ := token_decision_split (n := 2) (m := 2) observed
      have same := (first.2.2.2.2 middle front).1
      cases same
      exact (second.2.2.2.2 actual back).1
    by_cases paren : (readByteReg st .al).toNat≤41
    · have target : (tokenDecisionTwo st).ip=118 := by
        simpa [tokenDecisionOne,tokenDecisionTwo,tokenDecisionThree,tokenStageTarget,tokenStageTest,show readByteReg (tokenStageJump .space st) .al=readByteReg st .al from oneAl,paren] using two.entry
      have post : TokenDecisionPost st (tokenDecisionTwo st) :=
        ⟨by simpa [tokenDecisionTarget,space,paren] using target,
          two.memory.trans one.memory,two.segments.trans one.segments,two.registers.trans one.registers,
          two.direction.trans one.direction,two.interrupt.trans one.interrupt,two.trap.trans one.trap⟩
      have result := And.intro (bios_execution_steps runTwo) (And.intro runTwo (And.intro second.2.2.1 (And.intro post
        (show ∀ actual, ArchitectureCore.Steps 4 st actual → actual=tokenDecisionTwo st ∧ BiosExecution 4 st actual world world [] ∧ TokenDecisionPost st actual from by
          intro actual observed
          have same := sameTwo actual observed
          exact ⟨same,by rw [same]; exact runTwo,by rw [same]; exact post⟩))))
      simpa only [tokenDecisionOne,tokenDecisionTwo,tokenDecisionThree,tokenDecisionCount,tokenDecisionState,if_neg space,if_pos paren] using result
    · have twoIp : (tokenDecisionTwo st).ip=113 := by
        simpa [tokenDecisionOne,tokenDecisionTwo,tokenDecisionThree,tokenStageTarget,tokenStageTest,show readByteReg (tokenStageJump .space st) .al=readByteReg st .al from oneAl,paren] using two.entry
      have third := token_stage_execution .lookahead second.2.2.1 twoIp world
      have three := third.2.2.2.1
      have twoDl : readByteReg (tokenDecisionTwo st) .dl=readByteReg st .dl := by unfold tokenDecisionTwo tokenDecisionOne readByteReg; rw [two.registers,one.registers]
      have target : (tokenDecisionThree st).ip=tokenDecisionTarget (readByteReg st .al) (readByteReg st .dl) := by
        simpa [tokenDecisionOne,tokenDecisionTwo,tokenDecisionThree,tokenDecisionTarget,space,paren,tokenStageTarget,tokenStageTest,show readByteReg (tokenStageJump .paren (tokenStageJump .space st)) .dl=readByteReg st .dl from twoDl] using three.entry
      have post : TokenDecisionPost st (tokenDecisionThree st) :=
        ⟨target,three.memory.trans (two.memory.trans one.memory),three.segments.trans (two.segments.trans one.segments),
          three.registers.trans (two.registers.trans one.registers),three.direction.trans (two.direction.trans one.direction),
          three.interrupt.trans (two.interrupt.trans one.interrupt),three.trap.trans (two.trap.trans one.trap)⟩
      have runThree : BiosExecution 6 st (tokenDecisionThree st) world world [] := by
        simpa only [tokenDecisionThree,tokenDecisionTwo,tokenDecisionOne,List.nil_append] using bios_execution_append runTwo third.2.1
      have sameThree : ∀ actual, ArchitectureCore.Steps 6 st actual → actual=tokenDecisionThree st := by
        intro actual observed
        obtain ⟨middle,front,back⟩ := token_decision_split (n := 4) (m := 2) observed
        have same := sameTwo middle front
        cases same
        exact (third.2.2.2.2 actual back).1
      have result := And.intro (bios_execution_steps runThree) (And.intro runThree (And.intro third.2.2.1 (And.intro post
        (show ∀ actual, ArchitectureCore.Steps 6 st actual → actual=tokenDecisionThree st ∧ BiosExecution 6 st actual world world [] ∧ TokenDecisionPost st actual from by
          intro actual observed
          have same := sameThree actual observed
          exact ⟨same,by rw [same]; exact runThree,by rw [same]; exact post⟩))))
      simpa only [tokenDecisionOne,tokenDecisionTwo,tokenDecisionThree,tokenDecisionCount,tokenDecisionState,if_neg space,if_neg paren] using result

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_decision_execution
