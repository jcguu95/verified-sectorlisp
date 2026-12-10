import SectorLisp.X86.InternCallerGuards
import SectorLisp.X86.InternPreparation
import SectorLisp.X86.BiosExecutionPrefix

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Extract the actual MOV/SUB/INC/XOR190..195 preparation from the same
arbitrary caller-return execution. Its actual XOR AF, count/candidate frame,
guarded prefix and remaining execution are retained. -/
theorem intern_preparation_caller_prefix {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=190)
    (active : ¬internCallerBoundary original st)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=remaining+4 ∧
      BiosExecutionPrefix (internCallerBoundary original) 4 st (internPreparation4 auxiliary st) world world [] ∧
      BiosExecutionUntil (internCallerBoundary original) remaining (internPreparation4 auxiliary st) out world after events ∧
      InternPreparationPost st (internPreparation4 auxiliary st) := by
  obtain ⟨auxiliary1,remaining1,equal1,guard1,tail1⟩ :=
    intern_until_cpu_head code .lengthStart entry (intern_caller_run_nonempty active run) run
  change BiosExecutionUntil (internCallerBoundary original) remaining1 (internPreparation1 st) out world after events at tail1
  have code1 : RuntimeCodeLoaded (internPreparation1 st) := code
  have entry1 : (internPreparation1 st).ip=192 := by
    change st.ip+2=192
    rw [entry]
    rfl
  have stack1 : (internPreparation1 st).regs .sp=st.regs .sp := rfl
  have active1 : ¬internCallerBoundary original (internPreparation1 st) := by
    change ¬(internPreparation1 st).regs .sp=original.regs .sp+2
    rw [stack1]
    exact active
  obtain ⟨auxiliary2,remaining2,equal2,guard2,tail2⟩ :=
    intern_until_cpu_head code1 .subtractStart entry1 (intern_caller_run_nonempty active1 tail1) tail1
  change BiosExecutionUntil (internCallerBoundary original) remaining2 (internPreparation2 st) out world after events at tail2
  have code2 : RuntimeCodeLoaded (internPreparation2 st) := code
  have entry2 : (internPreparation2 st).ip=194 := by
    change (internPreparation1 st).ip+2=194
    rw [entry1]
    rfl
  have stack2 : (internPreparation2 st).regs .sp=st.regs .sp := rfl
  have active2 : ¬internCallerBoundary original (internPreparation2 st) := by
    change ¬(internPreparation2 st).regs .sp=original.regs .sp+2
    rw [stack2]
    exact active
  obtain ⟨auxiliary3,remaining3,equal3,guard3,tail3⟩ :=
    intern_until_cpu_head code2 .includeNul entry2 (intern_caller_run_nonempty active2 tail2) tail2
  change BiosExecutionUntil (internCallerBoundary original) remaining3 (internPreparation3 st) out world after events at tail3
  have code3 : RuntimeCodeLoaded (internPreparation3 st) := code
  have entry3 : (internPreparation3 st).ip=195 := by
    change (internPreparation2 st).ip+1=195
    rw [entry2]
    rfl
  have stack3 : (internPreparation3 st).regs .sp=st.regs .sp := rfl
  have active3 : ¬internCallerBoundary original (internPreparation3 st) := by
    change ¬(internPreparation3 st).regs .sp=original.regs .sp+2
    rw [stack3]
    exact active
  obtain ⟨auxiliary,remaining4,equal4,guard4,tail4⟩ :=
    intern_until_cpu_head code3 .resetCandidate entry3 (intern_caller_run_nonempty active3 tail3) tail3
  change BiosExecutionUntil (internCallerBoundary original) remaining4 (internPreparation4 auxiliary st) out world after events at tail4
  have step1 : RuntimeCore.Step st (internPreparation1 st) :=
    ⟨auxiliary1,intern_site_step code .lengthStart entry auxiliary1⟩
  have step2 : RuntimeCore.Step (internPreparation1 st) (internPreparation2 st) :=
    ⟨auxiliary2,intern_site_step code1 .subtractStart entry1 auxiliary2⟩
  have step3 : RuntimeCore.Step (internPreparation2 st) (internPreparation3 st) :=
    ⟨auxiliary3,intern_site_step code2 .includeNul entry2 auxiliary3⟩
  have step4 : RuntimeCore.Step (internPreparation3 st) (internPreparation4 auxiliary st) :=
    ⟨auxiliary,intern_site_step code3 .resetCandidate entry3 auxiliary⟩
  have observedPrefix : BiosExecutionPrefix (internCallerBoundary original) 4 st (internPreparation4 auxiliary st) world world [] :=
    .cpu active step1 (.cpu active1 step2 (.cpu active2 step3 (.cpu active3 step4 (.zero _ world))))
  exact ⟨auxiliary,remaining4,by omega,observedPrefix,tail4,intern_preparation_post entry auxiliary⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_preparation_caller_prefix
