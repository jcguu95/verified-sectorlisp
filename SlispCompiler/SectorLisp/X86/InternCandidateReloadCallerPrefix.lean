import SectorLisp.X86.InternCallerGuards
import SectorLisp.X86.InternCandidateReload
import SectorLisp.X86.BiosExecutionPrefix

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- POP SI197/PUSH SI198 is extracted from the same arbitrary finite Intern
first-return execution. The transient SP after POP is proved internal;
PUSH writes exactly the saved bytes just loaded. The actual caller-depth
guards, complete reload frame, and untouched remaining return trace survive. -/
theorem intern_candidate_reload_caller_prefix {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=197)
    (stack : st.regs .sp=original.regs .sp-2)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    ∃ remaining : Nat, count=remaining+2 ∧
      BiosExecutionPrefix (internCallerBoundary original) 2 st (internCandidateReload2 st) world world [] ∧
      BiosExecutionUntil (internCallerBoundary original) remaining (internCandidateReload2 st) out world after events ∧
      RuntimeCodeLoaded (internCandidateReload2 st) ∧ InternCandidateReloadPost st (internCandidateReload2 st) := by
  have active := intern_caller_saved_stack_active stack
  obtain ⟨auxiliary,remaining,equal,guard,tail⟩ := intern_until_cpu_head code .reload entry
    (intern_caller_run_nonempty active run) run
  change BiosExecutionUntil (internCallerBoundary original) remaining (internCandidateReload1 st) out world after events at tail
  have nextCode : RuntimeCodeLoaded (internCandidateReload1 st) := code
  have nextEntry : (internCandidateReload1 st).ip=198 := by
    change st.ip+1=198
    rw [entry]
    rfl
  have nextStack : (internCandidateReload1 st).regs .sp=original.regs .sp := by
    change st.regs .sp+2=original.regs .sp
    rw [stack]
    exact intern_saved_stack_pop _
  have nextActive := intern_caller_same_stack_active nextStack
  obtain ⟨secondAuxiliary,rest,secondEqual,secondGuard,secondTail⟩ :=
    intern_until_cpu_head nextCode .resave nextEntry (intern_caller_run_nonempty nextActive tail) tail
  change BiosExecutionUntil (internCallerBoundary original) rest (internCandidateReload2 st) out world after events at secondTail
  have first : RuntimeCore.Step st (internCandidateReload1 st) :=
    ⟨auxiliary,intern_site_step code .reload entry auxiliary⟩
  have second : RuntimeCore.Step (internCandidateReload1 st) (internCandidateReload2 st) :=
    ⟨secondAuxiliary,intern_site_step nextCode .resave nextEntry secondAuxiliary⟩
  have observedPrefix : BiosExecutionPrefix (internCallerBoundary original) 2 st (internCandidateReload2 st) world world [] :=
    .cpu active first (.cpu nextActive second (.zero _ world))
  obtain ⟨ignored,existsRun,existsBios,existsCode,existsPost,all⟩ := intern_candidate_reload_execution code entry world
  obtain ⟨prefixBios,restoredCode,restoredPost⟩ := all (internCandidateReload2 st) (bios_prefix_steps observedPrefix)
  exact ⟨rest,by omega,observedPrefix,secondTail,restoredCode,restoredPost⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_candidate_reload_caller_prefix
