import SectorLisp.X86.InternCandidateReloadCallerPrefix
import SectorLisp.X86.InternCandidatePrelude

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Extract MOV/MOV/CMP/JE199..205 from an arbitrary caller-return run.
The branch follows the actual candidate RAM byte; all four operational
boundary guards and the original remaining execution are preserved. -/
theorem intern_candidate_tail_caller_prefix {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=199) (zero : readByteReg st .bh=0)
    (active : ¬internCallerBoundary original st)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    ∃ remaining : Nat, count=remaining+4 ∧
      BiosExecutionPrefix (internCallerBoundary original) 4 st (internCandidateTail4 st) world world [] ∧
      BiosExecutionUntil (internCallerBoundary original) remaining (internCandidateTail4 st) out world after events ∧
      InternCandidateTailPost st (internCandidateTail4 st) := by
  obtain ⟨auxiliary1,remaining1,equal1,guard1,tail1⟩ :=
    intern_until_cpu_head code .count entry (intern_caller_run_nonempty active run) run
  change BiosExecutionUntil (internCallerBoundary original) remaining1 (internCandidateTail1 st) out world after events at tail1
  have code1 : RuntimeCodeLoaded (internCandidateTail1 st) := code
  have entry1 : (internCandidateTail1 st).ip=201 := by
    change st.ip+2=201
    rw [entry]
    rfl
  have stack1 : (internCandidateTail1 st).regs .sp=st.regs .sp := rfl
  have active1 : ¬internCallerBoundary original (internCandidateTail1 st) := by
    change ¬(internCandidateTail1 st).regs .sp=original.regs .sp+2
    rw [stack1]
    exact active
  obtain ⟨auxiliary2,remaining2,equal2,guard2,tail2⟩ :=
    intern_until_cpu_head code1 .candidate entry1 (intern_caller_run_nonempty active1 tail1) tail1
  change BiosExecutionUntil (internCallerBoundary original) remaining2 (internCandidateTail2 st) out world after events at tail2
  have code2 : RuntimeCodeLoaded (internCandidateTail2 st) := code
  have entry2 : (internCandidateTail2 st).ip=203 := by
    change (internCandidateTail1 st).ip+2=203
    rw [entry1]
    rfl
  have stack2 : (internCandidateTail2 st).regs .sp=st.regs .sp := rfl
  have active2 : ¬internCallerBoundary original (internCandidateTail2 st) := by
    change ¬(internCandidateTail2 st).regs .sp=original.regs .sp+2
    rw [stack2]
    exact active
  obtain ⟨auxiliary3,remaining3,equal3,guard3,tail3⟩ :=
    intern_until_cpu_head code2 .compareEmpty entry2 (intern_caller_run_nonempty active2 tail2) tail2
  change BiosExecutionUntil (internCallerBoundary original) remaining3 (internCandidateTail3 st) out world after events at tail3
  have code3 : RuntimeCodeLoaded (internCandidateTail3 st) := code
  have entry3 : (internCandidateTail3 st).ip=205 := by
    change (internCandidateTail2 st).ip+2=205
    rw [entry2]
    rfl
  have stack3 : (internCandidateTail3 st).regs .sp=st.regs .sp := rfl
  have active3 : ¬internCallerBoundary original (internCandidateTail3 st) := by
    change ¬(internCandidateTail3 st).regs .sp=original.regs .sp+2
    rw [stack3]
    exact active
  obtain ⟨auxiliary4,remaining4,equal4,guard4,tail4⟩ :=
    intern_until_cpu_head code3 .emptyBranch entry3 (intern_caller_run_nonempty active3 tail3) tail3
  change BiosExecutionUntil (internCallerBoundary original) remaining4 (internCandidateTail4 st) out world after events at tail4
  have first : RuntimeCore.Step st (internCandidateTail1 st) :=
    ⟨auxiliary1,intern_site_step code .count entry auxiliary1⟩
  have second : RuntimeCore.Step (internCandidateTail1 st) (internCandidateTail2 st) :=
    ⟨auxiliary2,intern_site_step code1 .candidate entry1 auxiliary2⟩
  have third : RuntimeCore.Step (internCandidateTail2 st) (internCandidateTail3 st) :=
    ⟨auxiliary3,intern_site_step code2 .compareEmpty entry2 auxiliary3⟩
  have fourth : RuntimeCore.Step (internCandidateTail3 st) (internCandidateTail4 st) :=
    ⟨auxiliary4,intern_site_step code3 .emptyBranch entry3 auxiliary4⟩
  have observedPrefix : BiosExecutionPrefix (internCallerBoundary original) 4 st (internCandidateTail4 st) world world [] :=
    .cpu active first (.cpu active1 second (.cpu active2 third (.cpu active3 fourth (.zero _ world))))
  obtain ⟨ignored,existsRun,existsBios,existsPost,all⟩ := intern_candidate_tail_execution code entry zero world
  obtain ⟨prefixBios,post⟩ := all (internCandidateTail4 st) (bios_prefix_steps observedPrefix)
  exact ⟨remaining4,by omega,observedPrefix,tail4,post⟩

/-- All six actual setup instructions are cut from the same arbitrary
finite Intern first-return execution. Saved token, count, candidate address,
SP/memory frames and the actual empty-versus-compare branch are derived;
no selected setup budget or successful machine post is an input premise. -/
theorem intern_candidate_prelude_caller_prefix {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=197) (zero : readByteReg st .bh=0)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    ∃ remaining : Nat, count=remaining+6 ∧
      BiosExecutionPrefix (internCallerBoundary original) 6 st
        (internCandidateTail4 (internCandidateReload2 st)) world world [] ∧
      BiosExecutionUntil (internCallerBoundary original) remaining
        (internCandidateTail4 (internCandidateReload2 st)) out world after events ∧
      InternCandidatePreludePost st (internCandidateTail4 (internCandidateReload2 st)) := by
  obtain ⟨reloadRemaining,reloadCost,reloadPrefix,reloadTail,reloadCode,reloadPost⟩ :=
    intern_candidate_reload_caller_prefix code entry stack run
  have reloadZero : readByteReg (internCandidateReload2 st) .bh=0 := by
    simp only [readByteReg,byteRegWord,byteRegHigh,ite_true,ite_false]
    rw [reloadPost.registers .bx (by decide)]
    exact zero
  have reloadStack : (internCandidateReload2 st).regs .sp=original.regs .sp-2 := reloadPost.stack.trans stack
  obtain ⟨remaining,tailCost,tailPrefix,tailRun,tailPost⟩ :=
    intern_candidate_tail_caller_prefix reloadCode reloadPost.entry reloadZero
      (intern_caller_saved_stack_active reloadStack) reloadTail
  have observedPrefix : BiosExecutionPrefix (internCallerBoundary original) 6 st
      (internCandidateTail4 (internCandidateReload2 st)) world world [] := by
    simpa only [List.nil_append] using bios_prefix_append reloadPrefix tailPrefix
  obtain ⟨ignored,existsRun,existsBios,existsPost,all⟩ := intern_candidate_prelude_execution code entry zero world
  obtain ⟨prefixBios,post⟩ := all (internCandidateTail4 (internCandidateReload2 st)) (bios_prefix_steps observedPrefix)
  exact ⟨remaining,by omega,observedPrefix,tailRun,post⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_candidate_tail_caller_prefix
#print axioms SectorLisp.X86.intern_candidate_prelude_caller_prefix
