import SectorLisp.X86.KeyboardContextTransportKernelCheck
import SectorLisp.X86.AdmittedTraceCutKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedFullCpuHeadDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY / UNCOMPILED. Fixed FullCore steps consume the original
SAME observation. Runtime decoding excludes service at the actual head;
a genuine prefix with empty events has only CPU constructors. -/
theorem admitted_until_full_cpu_head {Protected : Address → Prop}
    {halt : State → Prop} {count : Nat} {before expected out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (instruction : FullCore.step before=some expected) (active : ¬halt before)
    (run : AdmittedBiosUntil Protected halt count before out world after events) :
    ∃ remaining : Nat, count=remaining+1 ∧
      OutsideInterpreterWriteFrame before expected ∧
      AdmittedBiosUntil Protected halt remaining expected out world after events := by
  have original := ArchitectureCore.full_step_all_choices instruction false
  cases recognized : RuntimeCore.decode (fetch before) with
  | none => simp [RuntimeCore.stepWithAuxiliary,recognized] at original
  | some pair =>
    rcases pair with ⟨operation,length⟩
    cases run with
    | done stopped => exact False.elim (active stopped)
    | cpu originalActive first frame tail =>
      have same := ArchitectureCore.full_step_exact instruction (ArchitectureCore.base_step_lift first)
      rw [same] at frame tail
      exact ⟨_,rfl,frame,tail⟩
    | service originalActive call tail =>
      cases call with
      | run layout decoded valid body service vectorMatches abi frame =>
        have same := Option.some.inj ((ArchitectureCore.base_decode recognized).symm.trans decoded)
        cases same

private theorem admitted_prefix_full_cpu_head {Protected : Address → Prop}
    {halt : State → Prop} {count : Nat} {before expected out : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (instruction : FullCore.step before=some expected) (positive : 0<count)
    (guarded : AdmittedBiosPrefix Protected halt count before out world after events) :
    ∃ remaining : Nat, count=remaining+1 ∧ ¬halt before ∧
      AdmittedBiosPrefix Protected halt remaining expected out world after events := by
  have original := ArchitectureCore.full_step_all_choices instruction false
  cases recognized : RuntimeCore.decode (fetch before) with
  | none => simp [RuntimeCore.stepWithAuxiliary,recognized] at original
  | some pair =>
    rcases pair with ⟨operation,length⟩
    cases guarded with
    | zero before world => omega
    | cpu originalActive first frame tail =>
      have same := ArchitectureCore.full_step_exact instruction (ArchitectureCore.base_step_lift first)
      rw [same] at tail
      exact ⟨_,rfl,originalActive,tail⟩
    | service originalActive call tail =>
      cases call with
      | run layout decoded valid body service vectorMatches abi frame =>
        have same := Option.some.inj ((ArchitectureCore.base_decode recognized).symm.trans decoded)
        cases same

/-- A guarded pure-CPU prefix with actual deterministic FullCore steps is
consumed by the SAME observed execution. The prefix supplies real guards and
frames; no child return endpoint or prescribed observed count is assumed. -/
theorem admitted_full_prefix_suffix {Protected : Address → Prop} {halt : State → Prop}
    {n count : Nat} {before middle actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (full : FullCore.Steps n before middle)
    (guarded : AdmittedBiosPrefix Protected halt n before middle world world [])
    (run : AdmittedBiosUntil Protected halt count before actual world after events) :
    ∃ remaining : Nat, count=n+remaining ∧
      AdmittedBiosUntil Protected halt remaining middle actual world after events := by
  revert count actual world after events
  induction full with
  | zero before =>
    intro count actual world after events guarded run
    exact ⟨count,by omega,run⟩
  | @succ n before first middle instruction tail ih =>
    intro count actual world after events guarded run
    obtain ⟨prefixCount,prefixCost,active,actualPrefix⟩ :=
      admitted_prefix_full_cpu_head instruction (by omega) guarded
    have prefixCountEq : prefixCount=n := by omega
    subst prefixCount
    obtain ⟨countTail,headCost,actualFrame,suffix⟩ := admitted_until_full_cpu_head instruction active run
    obtain ⟨remaining,tailCost,last⟩ := ih actualPrefix suffix
    exact ⟨remaining,by omega,last⟩


end SectorLisp.X86.FirmwareAdmittedFullCpuHeadDraft

#print axioms SectorLisp.X86.FirmwareAdmittedFullCpuHeadDraft.admitted_until_full_cpu_head
#print axioms SectorLisp.X86.FirmwareAdmittedFullCpuHeadDraft.admitted_full_prefix_suffix
