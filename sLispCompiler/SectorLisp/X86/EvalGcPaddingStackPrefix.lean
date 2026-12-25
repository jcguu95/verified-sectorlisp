import SectorLisp.X86.EvalGcPadding
import SectorLisp.X86.CoreStackPrefix
import SectorLisp.X86.RuntimeGc

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- All seven real440 padding/partition instructions are original Core
actions with unchanged SP. This derives the input stack ceiling, retaining
the established code and448 entry, rather than assuming a no-stop path. -/
theorem eval_gc_padding_stack_prefix {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip=440) :
    CoreStackPrefix (st.regs .sp).toNat 7 st (evalGcPadding7 st) ∧
    RuntimeCodeLoaded (evalGcPadding7 st) ∧ (evalGcPadding7 st).ip=448 := by
  have frame1 : EvalGcPaddingFrame st (evalGcPadding1 st) := eval_gc_padding_action_frame .nop0 st
  have ip1 : (evalGcPadding1 st).ip=441 := by
    change st.ip+1=441
    rw [entry]
    rfl
  have code1 : RuntimeCodeLoaded (evalGcPadding1 st) := by
    intro j inside
    simpa [frame1.memory,frame1.segments] using loaded j inside
  have sp1 : (evalGcPadding1 st).regs .sp=st.regs .sp :=
    (frame1.registers .sp (by decide))
  have action1 : step st=some (evalGcPadding1 st) :=
    step_runtime_loaded (instruction := .xchgReg .ax .ax) (length := 1) loaded 440 entry (by decide) (by decide)
  have frame2 : EvalGcPaddingFrame (evalGcPadding1 st) (evalGcPadding2 st) := eval_gc_padding_action_frame .nop1 (evalGcPadding1 st)
  have ip2 : (evalGcPadding2 st).ip=442 := by
    change (evalGcPadding1 st).ip+1=442
    rw [ip1]
    rfl
  have code2 : RuntimeCodeLoaded (evalGcPadding2 st) := by
    intro j inside
    simpa [frame2.memory,frame2.segments] using code1 j inside
  have sp2 : (evalGcPadding2 st).regs .sp=st.regs .sp :=
    (frame2.registers .sp (by decide)).trans sp1
  have action2 : step (evalGcPadding1 st)=some (evalGcPadding2 st) :=
    step_runtime_loaded (instruction := .xchgReg .ax .ax) (length := 1) code1 441 ip1 (by decide) (by decide)
  have frame3 : EvalGcPaddingFrame (evalGcPadding2 st) (evalGcPadding3 st) := eval_gc_padding_action_frame .nop2 (evalGcPadding2 st)
  have ip3 : (evalGcPadding3 st).ip=443 := by
    change (evalGcPadding2 st).ip+1=443
    rw [ip2]
    rfl
  have code3 : RuntimeCodeLoaded (evalGcPadding3 st) := by
    intro j inside
    simpa [frame3.memory,frame3.segments] using code2 j inside
  have sp3 : (evalGcPadding3 st).regs .sp=st.regs .sp :=
    (frame3.registers .sp (by decide)).trans sp2
  have action3 : step (evalGcPadding2 st)=some (evalGcPadding3 st) :=
    step_runtime_loaded (instruction := .xchgReg .ax .ax) (length := 1) code2 442 ip2 (by decide) (by decide)
  have frame4 : EvalGcPaddingFrame (evalGcPadding3 st) (evalGcPadding4 st) := eval_gc_padding_action_frame .nop3 (evalGcPadding3 st)
  have ip4 : (evalGcPadding4 st).ip=444 := by
    change (evalGcPadding3 st).ip+1=444
    rw [ip3]
    rfl
  have code4 : RuntimeCodeLoaded (evalGcPadding4 st) := by
    intro j inside
    simpa [frame4.memory,frame4.segments] using code3 j inside
  have sp4 : (evalGcPadding4 st).regs .sp=st.regs .sp :=
    (frame4.registers .sp (by decide)).trans sp3
  have action4 : step (evalGcPadding3 st)=some (evalGcPadding4 st) :=
    step_runtime_loaded (instruction := .xchgReg .ax .ax) (length := 1) code3 443 ip3 (by decide) (by decide)
  have frame5 : EvalGcPaddingFrame (evalGcPadding4 st) (evalGcPadding5 st) := eval_gc_padding_action_frame .nop4 (evalGcPadding4 st)
  have ip5 : (evalGcPadding5 st).ip=445 := by
    change (evalGcPadding4 st).ip+1=445
    rw [ip4]
    rfl
  have code5 : RuntimeCodeLoaded (evalGcPadding5 st) := by
    intro j inside
    simpa [frame5.memory,frame5.segments] using code4 j inside
  have sp5 : (evalGcPadding5 st).regs .sp=st.regs .sp :=
    (frame5.registers .sp (by decide)).trans sp4
  have action5 : step (evalGcPadding4 st)=some (evalGcPadding5 st) :=
    step_runtime_loaded (instruction := .xchgReg .ax .ax) (length := 1) code4 444 ip4 (by decide) (by decide)
  have frame6 : EvalGcPaddingFrame (evalGcPadding5 st) (evalGcPadding6 st) := eval_gc_padding_action_frame .nop5 (evalGcPadding5 st)
  have ip6 : (evalGcPadding6 st).ip=446 := by
    change (evalGcPadding5 st).ip+1=446
    rw [ip5]
    rfl
  have code6 : RuntimeCodeLoaded (evalGcPadding6 st) := by
    intro j inside
    simpa [frame6.memory,frame6.segments] using code5 j inside
  have sp6 : (evalGcPadding6 st).regs .sp=st.regs .sp :=
    (frame6.registers .sp (by decide)).trans sp5
  have action6 : step (evalGcPadding5 st)=some (evalGcPadding6 st) :=
    step_runtime_loaded (instruction := .xchgReg .ax .ax) (length := 1) code5 445 ip5 (by decide) (by decide)
  have frame7 : EvalGcPaddingFrame (evalGcPadding6 st) (evalGcPadding7 st) := eval_gc_padding_action_frame .adjustDl (evalGcPadding6 st)
  have ip7 : (evalGcPadding7 st).ip=448 := by
    change (byteAluData (setIp (evalGcPadding6 st) ((evalGcPadding6 st).ip+2)) .add .dl
      (readByteOperand (evalGcPadding6 st) (.reg .dl))).ip=448
    rw [byteAlu_ip]
    change (evalGcPadding6 st).ip+2=448
    rw [ip6]
    rfl
  have code7 : RuntimeCodeLoaded (evalGcPadding7 st) := by
    intro j inside
    simpa [frame7.memory,frame7.segments] using code6 j inside
  have sp7 : (evalGcPadding7 st).regs .sp=st.regs .sp :=
    (frame7.registers .sp (by decide)).trans sp6
  have action7 : step (evalGcPadding6 st)=some (evalGcPadding7 st) :=
    step_runtime_loaded (instruction := .aluByte .add .dl (.reg .dl)) (length := 2) code6 446 ip6 (by decide) (by decide)
  exact ⟨(.succ (Nat.le_refl _) action1 (.succ (by simpa only [sp1] using Nat.le_refl (st.regs .sp).toNat) action2 (.succ (by simpa only [sp2] using Nat.le_refl (st.regs .sp).toNat) action3 (.succ (by simpa only [sp3] using Nat.le_refl (st.regs .sp).toNat) action4 (.succ (by simpa only [sp4] using Nat.le_refl (st.regs .sp).toNat) action5 (.succ (by simpa only [sp5] using Nat.le_refl (st.regs .sp).toNat) action6 (.succ (by simpa only [sp6] using Nat.le_refl (st.regs .sp).toNat) action7 (.zero _)))))))),code7,ip7⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_gc_padding_stack_prefix
