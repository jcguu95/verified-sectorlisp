import SectorLisp.X86.BiosUntilFullCpuHead
import SectorLisp.X86.RuntimeGc
import SectorLisp.X86.InternCallerGuards

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 48000000

/-- Any finite actual Cons240 first-caller-return takes exactly the six real
instructions and returns cons6. The actual two heap stores preserve each
later opcode by initial ConsSpace. SP stays at the input caller depth through
XCHG/store/store/LEA/XCHG, then the fetched RET reaches the caller boundary.
No supplied suffix budget, output frame or BIOS event sequence is required. -/
theorem cons_until_caller_return {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=240) (space : ConsSpace st)
    (stack : st.regs .sp=original.regs .sp)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    count=6 ∧ out=cons6 st ∧ after=world ∧ events=[] := by
  obtain ⟨l1,l2,l3,l4,l5,l6⟩ := cons_runtime_loaded code space
  have ip1 : (cons1 st).ip=242 := by x86_cons_simp; rw [entry]; rfl
  have ip2 : (cons2 st).ip=244 := by x86_cons_simp; rw [entry]; rfl
  have ip3 : (cons3 st).ip=246 := by x86_cons_simp; rw [entry]; rfl
  have ip4 : (cons4 st).ip=249 := by x86_cons_simp; rw [entry]; rfl
  have ip5 : (cons5 st).ip=250 := by x86_cons_simp; rw [entry]; rfl
  have s0 : FullCore.step st=some (cons1 st) :=
    FullCore.core_step_lift (step_runtime_loaded code 240 entry (by decide) cons_window_0)
  have s1 : FullCore.step (cons1 st)=some (cons2 st) :=
    FullCore.core_step_lift (step_runtime_loaded l1 242 ip1 (by decide) cons_window_1)
  have s2 : FullCore.step (cons2 st)=some (cons3 st) :=
    FullCore.core_step_lift (step_runtime_loaded l2 244 ip2 (by decide) cons_window_2)
  have s3 : FullCore.step (cons3 st)=some (cons4 st) :=
    FullCore.core_step_lift (step_runtime_loaded l3 246 ip3 (by decide) cons_window_3)
  have s4 : FullCore.step (cons4 st)=some (cons5 st) :=
    FullCore.core_step_lift (step_runtime_loaded l4 249 ip4 (by decide) cons_window_4)
  have s5 : FullCore.step (cons5 st)=some (cons6 st) :=
    FullCore.core_step_lift (step_runtime_loaded l5 250 ip5 (by decide) cons_window_5)
  have active0 := intern_caller_same_stack_active stack
  have active1 : ¬internCallerBoundary original (cons1 st) :=
    intern_caller_same_stack_active (show (cons1 st).regs .sp=original.regs .sp from stack)
  have active2 : ¬internCallerBoundary original (cons2 st) :=
    intern_caller_same_stack_active (show (cons2 st).regs .sp=original.regs .sp from stack)
  have active3 : ¬internCallerBoundary original (cons3 st) :=
    intern_caller_same_stack_active (show (cons3 st).regs .sp=original.regs .sp from stack)
  have active4 : ¬internCallerBoundary original (cons4 st) :=
    intern_caller_same_stack_active (show (cons4 st).regs .sp=original.regs .sp from stack)
  have active5 : ¬internCallerBoundary original (cons5 st) :=
    intern_caller_same_stack_active (show (cons5 st).regs .sp=original.regs .sp from stack)
  obtain ⟨n1,cost0,tail0⟩ := bios_until_full_cpu_head s0 active0 run
  obtain ⟨n2,cost1,tail1⟩ := bios_until_full_cpu_head s1 active1 tail0
  obtain ⟨n3,cost2,tail2⟩ := bios_until_full_cpu_head s2 active2 tail1
  obtain ⟨n4,cost3,tail3⟩ := bios_until_full_cpu_head s3 active3 tail2
  obtain ⟨n5,cost4,tail4⟩ := bios_until_full_cpu_head s4 active4 tail3
  obtain ⟨n6,cost5,tail5⟩ := bios_until_full_cpu_head s5 active5 tail4
  have stopped : internCallerBoundary original (cons6 st) := by
    change (cons6 st).regs .sp=original.regs .sp+2
    rw [cons6_regs,stack]
  obtain ⟨remainingZero,sameOut,sameWorld,empty⟩ := bios_until_at_stop tail5 stopped
  exact ⟨by omega,sameOut.symm,sameWorld.symm,empty⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.cons_until_caller_return
