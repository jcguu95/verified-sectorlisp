import SectorLisp.X86.EvalApplyFrames
import SectorLisp.X86.ArchitectureCore

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

inductive EvalGcPaddingSite where
  | nop0 | nop1 | nop2 | nop3 | nop4 | nop5 | adjustDl
  deriving DecidableEq, Repr

def evalGcPaddingOffset : EvalGcPaddingSite → Nat
  | .nop0 => 440
  | .nop1 => 441
  | .nop2 => 442
  | .nop3 => 443
  | .nop4 => 444
  | .nop5 => 445
  | .adjustDl => 446

def evalGcPaddingLength : EvalGcPaddingSite → Nat
  | .adjustDl => 2
  | _ => 1

def evalGcPaddingInstruction : EvalGcPaddingSite → RuntimeCore.Instruction
  | .adjustDl => .base (.base (.core (.aluByte .add .dl (.reg .dl))))
  | _ => .base (.base (.core (.xchgReg .ax .ax)))

/-- Six NOPs and the two real partition bytes ADD DL,DL are fixed-image sites. -/
theorem eval_gc_padding_certificate (site : EvalGcPaddingSite) (suffix : List Nat) :
    RuntimeCore.decode ((List.range (evalGcPaddingLength site)).map
      (fun i => binaryByte (evalGcPaddingOffset site+i)) ++ suffix) =
      some (evalGcPaddingInstruction site,evalGcPaddingLength site) := by
  cases site <;> cases suffix <;> rfl

theorem eval_gc_padding_step {st : State} (loaded : RuntimeCodeLoaded st) (site : EvalGcPaddingSite)
    (entry : st.ip = BitVec.ofNat 16 (evalGcPaddingOffset site)) :
    ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary st =
      some (RuntimeCore.execute auxiliary (evalGcPaddingInstruction site) (evalGcPaddingLength site) st) := by
  apply RuntimeCore.runtime_step_window loaded (evalGcPaddingOffset site) (evalGcPaddingLength site)
    entry (by cases site <;> decide) (by cases site <;> decide)
  exact eval_gc_padding_certificate site

theorem eval_gc_padding_architecture_step {st : State} (loaded : RuntimeCodeLoaded st) (site : EvalGcPaddingSite)
    (entry : st.ip = BitVec.ofNat 16 (evalGcPaddingOffset site)) (auxiliary : Bool) :
    ArchitectureCore.Step st (RuntimeCore.execute auxiliary (evalGcPaddingInstruction site) (evalGcPaddingLength site) st) :=
  ArchitectureCore.base_step_lift ⟨auxiliary,eval_gc_padding_step loaded site entry auxiliary⟩

structure EvalGcPaddingFrame (before out : State) : Prop where
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  registers : ∀ reg, reg ≠ .dx → out.regs reg = before.regs reg
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

/-- ADD may change DX and status flags; only the genuine frame is asserted. -/
theorem eval_gc_padding_action_frame (site : EvalGcPaddingSite) (st : State) :
    EvalGcPaddingFrame st (RuntimeCore.execute false (evalGcPaddingInstruction site) (evalGcPaddingLength site) st) := by
  cases site <;> refine ⟨rfl,rfl,?_,rfl,rfl,rfl⟩
  all_goals
    intro reg apart
    cases reg <;> simp_all [evalGcPaddingInstruction,evalGcPaddingLength,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,byteLocationAluData,readByteLocation,writeByteLocation,writeByteReg,
      byteRegWord,byteRegHigh,setReg,setIp,setFlags,byteAluData,readByteOperand,ite_true,ite_false]

private theorem padding_frame_trans {before middle out : State}
    (first : EvalGcPaddingFrame before middle) (second : EvalGcPaddingFrame middle out) : EvalGcPaddingFrame before out :=
  ⟨second.memory.trans first.memory,second.segments.trans first.segments,
    fun reg apart => (second.registers reg apart).trans (first.registers reg apart),
    second.direction.trans first.direction,second.interrupt.trans first.interrupt,second.trap.trans first.trap⟩

/-- Every instruction here has fully defined relevant status flags. -/
theorem eval_gc_padding_action_fixed (site : EvalGcPaddingSite) (st : State) (auxiliary : Bool) :
    RuntimeCore.execute auxiliary (evalGcPaddingInstruction site) (evalGcPaddingLength site) st =
      RuntimeCore.execute false (evalGcPaddingInstruction site) (evalGcPaddingLength site) st := by
  cases site <;> rfl

private theorem padding_decoded {st : State} (loaded : RuntimeCodeLoaded st) (site : EvalGcPaddingSite)
    (entry : st.ip = BitVec.ofNat 16 (evalGcPaddingOffset site)) :
    RuntimeCore.decode (fetch st) = some (evalGcPaddingInstruction site,evalGcPaddingLength site) := by
  have consumed := fetch_runtime_prefix loaded (evalGcPaddingOffset site) (evalGcPaddingLength site)
    entry (by cases site <;> decide) (by cases site <;> decide)
  have window := eval_gc_padding_certificate site ((fetch st).drop (evalGcPaddingLength site))
  rw [← consumed,List.take_append_drop] at window
  exact window

theorem eval_gc_padding_site_exact {st out : State} (loaded : RuntimeCodeLoaded st) (site : EvalGcPaddingSite)
    (entry : st.ip = BitVec.ofNat 16 (evalGcPaddingOffset site)) (actual : ArchitectureCore.Step st out) :
    out = RuntimeCore.execute false (evalGcPaddingInstruction site) (evalGcPaddingLength site) st := by
  obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict (padding_decoded loaded site entry) actual
  have same := Option.some.inj (transition.symm.trans (eval_gc_padding_step loaded site entry auxiliary))
  exact same.trans (eval_gc_padding_action_fixed site st auxiliary)

def evalGcPadding1 (st : State) := RuntimeCore.execute false (evalGcPaddingInstruction .nop0) 1 st
def evalGcPadding2 (st : State) := RuntimeCore.execute false (evalGcPaddingInstruction .nop1) 1 (evalGcPadding1 st)
def evalGcPadding3 (st : State) := RuntimeCore.execute false (evalGcPaddingInstruction .nop2) 1 (evalGcPadding2 st)
def evalGcPadding4 (st : State) := RuntimeCore.execute false (evalGcPaddingInstruction .nop3) 1 (evalGcPadding3 st)
def evalGcPadding5 (st : State) := RuntimeCore.execute false (evalGcPaddingInstruction .nop4) 1 (evalGcPadding4 st)
def evalGcPadding6 (st : State) := RuntimeCore.execute false (evalGcPaddingInstruction .nop5) 1 (evalGcPadding5 st)
def evalGcPadding7 (st : State) := RuntimeCore.execute false (evalGcPaddingInstruction .adjustDl) 2 (evalGcPadding6 st)

/-- The complete path writes no memory and preserves all registers except DX. -/
theorem eval_gc_padding_frame (st : State) : EvalGcPaddingFrame st (evalGcPadding7 st) := by
  have frame1 := eval_gc_padding_action_frame .nop0 st
  have frame2 := eval_gc_padding_action_frame .nop1 (evalGcPadding1 st)
  have frame3 := eval_gc_padding_action_frame .nop2 (evalGcPadding2 st)
  have frame4 := eval_gc_padding_action_frame .nop3 (evalGcPadding3 st)
  have frame5 := eval_gc_padding_action_frame .nop4 (evalGcPadding4 st)
  have frame6 := eval_gc_padding_action_frame .nop5 (evalGcPadding5 st)
  have frame7 := eval_gc_padding_action_frame .adjustDl (evalGcPadding6 st)
  exact (padding_frame_trans (padding_frame_trans (padding_frame_trans (padding_frame_trans (padding_frame_trans (padding_frame_trans frame1 frame2) frame3) frame4) frame5) frame6) frame7)

/-- All seven actual instructions reach the existing collection entry448. -/
theorem eval_gc_padding_execution {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 440) :
    ArchitectureCore.Steps 7 st (evalGcPadding7 st) ∧ (evalGcPadding7 st).ip = 448 ∧
      EvalGcPaddingFrame st (evalGcPadding7 st) ∧
      (∀ actual, ArchitectureCore.Steps 7 st actual → actual = evalGcPadding7 st) := by
  have frame1 := eval_gc_padding_action_frame .nop0 st
  have code1 : RuntimeCodeLoaded (evalGcPadding1 st) := by
    have preserved : EvalGcPaddingFrame st (evalGcPadding1 st) := frame1
    intro j bound
    simpa only [preserved.memory,preserved.segments] using loaded j bound
  have ip1 : (evalGcPadding1 st).ip = 441 := by
    change st.ip+1 = _
    rw [entry]
    rfl
  have frame2 := eval_gc_padding_action_frame .nop1 (evalGcPadding1 st)
  have code2 : RuntimeCodeLoaded (evalGcPadding2 st) := by
    have preserved : EvalGcPaddingFrame (evalGcPadding1 st) (evalGcPadding2 st) := frame2
    intro j bound
    simpa only [preserved.memory,preserved.segments] using code1 j bound
  have ip2 : (evalGcPadding2 st).ip = 442 := by
    change (evalGcPadding1 st).ip+1 = _
    rw [ip1]
    rfl
  have frame3 := eval_gc_padding_action_frame .nop2 (evalGcPadding2 st)
  have code3 : RuntimeCodeLoaded (evalGcPadding3 st) := by
    have preserved : EvalGcPaddingFrame (evalGcPadding2 st) (evalGcPadding3 st) := frame3
    intro j bound
    simpa only [preserved.memory,preserved.segments] using code2 j bound
  have ip3 : (evalGcPadding3 st).ip = 443 := by
    change (evalGcPadding2 st).ip+1 = _
    rw [ip2]
    rfl
  have frame4 := eval_gc_padding_action_frame .nop3 (evalGcPadding3 st)
  have code4 : RuntimeCodeLoaded (evalGcPadding4 st) := by
    have preserved : EvalGcPaddingFrame (evalGcPadding3 st) (evalGcPadding4 st) := frame4
    intro j bound
    simpa only [preserved.memory,preserved.segments] using code3 j bound
  have ip4 : (evalGcPadding4 st).ip = 444 := by
    change (evalGcPadding3 st).ip+1 = _
    rw [ip3]
    rfl
  have frame5 := eval_gc_padding_action_frame .nop4 (evalGcPadding4 st)
  have code5 : RuntimeCodeLoaded (evalGcPadding5 st) := by
    have preserved : EvalGcPaddingFrame (evalGcPadding4 st) (evalGcPadding5 st) := frame5
    intro j bound
    simpa only [preserved.memory,preserved.segments] using code4 j bound
  have ip5 : (evalGcPadding5 st).ip = 445 := by
    change (evalGcPadding4 st).ip+1 = _
    rw [ip4]
    rfl
  have frame6 := eval_gc_padding_action_frame .nop5 (evalGcPadding5 st)
  have code6 : RuntimeCodeLoaded (evalGcPadding6 st) := by
    have preserved : EvalGcPaddingFrame (evalGcPadding5 st) (evalGcPadding6 st) := frame6
    intro j bound
    simpa only [preserved.memory,preserved.segments] using code5 j bound
  have ip6 : (evalGcPadding6 st).ip = 446 := by
    change (evalGcPadding5 st).ip+1 = _
    rw [ip5]
    rfl
  have frame7 := eval_gc_padding_action_frame .adjustDl (evalGcPadding6 st)
  have code7 : RuntimeCodeLoaded (evalGcPadding7 st) := by
    have preserved : EvalGcPaddingFrame (evalGcPadding6 st) (evalGcPadding7 st) := frame7
    intro j bound
    simpa only [preserved.memory,preserved.segments] using code6 j bound
  have ip7 : (evalGcPadding7 st).ip = 448 := by
    change (evalGcPadding6 st).ip+2 = _
    rw [ip6]
    rfl
  have action1 := eval_gc_padding_architecture_step loaded .nop0 entry false
  have action2 := eval_gc_padding_architecture_step code1 .nop1 ip1 false
  have action3 := eval_gc_padding_architecture_step code2 .nop2 ip2 false
  have action4 := eval_gc_padding_architecture_step code3 .nop3 ip3 false
  have action5 := eval_gc_padding_architecture_step code4 .nop4 ip4 false
  have action6 := eval_gc_padding_architecture_step code5 .nop5 ip5 false
  have action7 := eval_gc_padding_architecture_step code6 .adjustDl ip6 false
  refine ⟨(.succ action1 (.succ action2 (.succ action3 (.succ action4 (.succ action5 (.succ action6 (.succ action7 (.zero _)))))))),ip7,eval_gc_padding_frame st,?_⟩
  intro actual observed
  cases observed with
  | succ actual1 tail1 =>
    have same1 := eval_gc_padding_site_exact loaded .nop0 entry actual1
    cases same1
    cases tail1 with
    | succ actual2 tail2 =>
      have same2 := eval_gc_padding_site_exact code1 .nop1 ip1 actual2
      cases same2
      cases tail2 with
      | succ actual3 tail3 =>
        have same3 := eval_gc_padding_site_exact code2 .nop2 ip2 actual3
        cases same3
        cases tail3 with
        | succ actual4 tail4 =>
          have same4 := eval_gc_padding_site_exact code3 .nop3 ip3 actual4
          cases same4
          cases tail4 with
          | succ actual5 tail5 =>
            have same5 := eval_gc_padding_site_exact code4 .nop4 ip4 actual5
            cases same5
            cases tail5 with
            | succ actual6 tail6 =>
              have same6 := eval_gc_padding_site_exact code5 .nop5 ip5 actual6
              cases same6
              cases tail6 with
              | succ actual7 tail7 =>
                have same7 := eval_gc_padding_site_exact code6 .adjustDl ip6 actual7
                cases same7
                cases tail7
                rfl

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_gc_padding_certificate
#print axioms SectorLisp.X86.eval_gc_padding_step
#print axioms SectorLisp.X86.eval_gc_padding_architecture_step
#print axioms SectorLisp.X86.eval_gc_padding_action_frame
#print axioms SectorLisp.X86.eval_gc_padding_action_fixed
#print axioms SectorLisp.X86.eval_gc_padding_site_exact
#print axioms SectorLisp.X86.eval_gc_padding_frame
#print axioms SectorLisp.X86.eval_gc_padding_execution
