import SectorLisp.X86.InternCallerGuards
import SectorLisp.X86.InternMismatchPrelude
import SectorLisp.X86.BiosExecutionPrefix

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

/-- Extract actual JE fallthrough, DEC and XOR from the same arbitrary
caller-return execution. XOR's actual allowed AF remains existential;
the full scan preparation frame and remaining execution are derived. -/
theorem intern_mismatch_caller_prefix {count : Nat} {original st out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded st) (entry : st.ip=209) (different : st.flags.zero=false)
    (active : ¬internCallerBoundary original st)
    (run : BiosExecutionUntil (internCallerBoundary original) count st out world after events) :
    ∃ (auxiliary : Bool) (remaining : Nat), count=remaining+3 ∧
      BiosExecutionPrefix (internCallerBoundary original) 3 st (internMismatchPrep3 auxiliary st) world world [] ∧
      BiosExecutionUntil (internCallerBoundary original) remaining (internMismatchPrep3 auxiliary st) out world after events ∧
      InternMismatchPrepPost st (internMismatchPrep3 auxiliary st) := by
  obtain ⟨firstAuxiliary,remaining1,equal1,guard1,tail1⟩ :=
    intern_until_cpu_head code .matchBranch entry (intern_caller_run_nonempty active run) run
  change BiosExecutionUntil (internCallerBoundary original) remaining1 (internMismatchPrep1 st) out world after events at tail1
  have firstMemory : (internMismatchPrep1 st).memory=st.memory := by intern_mismatch_prep_simp
  have firstSegments : (internMismatchPrep1 st).segments=st.segments := by intern_mismatch_prep_simp
  have firstStack : (internMismatchPrep1 st).regs .sp=st.regs .sp := by intern_mismatch_prep_simp
  have firstEntry : (internMismatchPrep1 st).ip=211 := by
    simp [internMismatchPrep1,internMismatchSiteInstruction,RuntimeCore.execute,
      LogicCore.execute,FullCore.execute,execute,conditionHolds,different,setIp,entry]
  have firstCode : RuntimeCodeLoaded (internMismatchPrep1 st) := by
    unfold RuntimeCodeLoaded
    rw [firstMemory,firstSegments]
    exact code
  have firstActive : ¬internCallerBoundary original (internMismatchPrep1 st) := by
    change ¬(internMismatchPrep1 st).regs .sp=original.regs .sp+2
    rw [firstStack]
    exact active
  obtain ⟨secondAuxiliary,remaining2,equal2,guard2,tail2⟩ :=
    intern_until_cpu_head firstCode .decrement firstEntry (intern_caller_run_nonempty firstActive tail1) tail1
  change BiosExecutionUntil (internCallerBoundary original) remaining2 (internMismatchPrep2 st) out world after events at tail2
  have secondMemory : (internMismatchPrep2 st).memory=st.memory := by intern_mismatch_prep_simp
  have secondSegments : (internMismatchPrep2 st).segments=st.segments := by intern_mismatch_prep_simp
  have secondStack : (internMismatchPrep2 st).regs .sp=st.regs .sp := by intern_mismatch_prep_simp
  have secondEntry : (internMismatchPrep2 st).ip=212 := by
    change (internMismatchPrep1 st).ip+1=212
    rw [firstEntry]
    rfl
  have secondCode : RuntimeCodeLoaded (internMismatchPrep2 st) := by
    unfold RuntimeCodeLoaded
    rw [secondMemory,secondSegments]
    exact code
  have secondActive : ¬internCallerBoundary original (internMismatchPrep2 st) := by
    change ¬(internMismatchPrep2 st).regs .sp=original.regs .sp+2
    rw [secondStack]
    exact active
  obtain ⟨auxiliary,remaining3,equal3,guard3,tail3⟩ :=
    intern_until_cpu_head secondCode .clear secondEntry (intern_caller_run_nonempty secondActive tail2) tail2
  change BiosExecutionUntil (internCallerBoundary original) remaining3 (internMismatchPrep3 auxiliary st) out world after events at tail3
  have first : RuntimeCore.Step st (internMismatchPrep1 st) :=
    ⟨firstAuxiliary,intern_site_step code .matchBranch entry firstAuxiliary⟩
  have second : RuntimeCore.Step (internMismatchPrep1 st) (internMismatchPrep2 st) :=
    ⟨secondAuxiliary,intern_site_step firstCode .decrement firstEntry secondAuxiliary⟩
  have third : RuntimeCore.Step (internMismatchPrep2 st) (internMismatchPrep3 auxiliary st) :=
    ⟨auxiliary,intern_site_step secondCode .clear secondEntry auxiliary⟩
  have observedPrefix : BiosExecutionPrefix (internCallerBoundary original) 3 st (internMismatchPrep3 auxiliary st) world world [] :=
    .cpu active first (.cpu firstActive second (.cpu secondActive third (.zero _ world)))
  exact ⟨auxiliary,remaining3,by omega,observedPrefix,tail3,intern_mismatch_prep_post entry different auxiliary⟩

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_mismatch_caller_prefix
