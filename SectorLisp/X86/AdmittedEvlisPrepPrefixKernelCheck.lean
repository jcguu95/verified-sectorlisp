import SectorLisp.X86.AdmittedEvlisPrepFramesKernelCheck
import SectorLisp.X86.AdmittedTraceCutKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEvlisPrepPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedEvlisPrepFrameDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host supplies real EvlisPrelude,
   AdmittedTraceCutKernelCheck and A's intrinsic-frame component r1466a.
   No callee execution, endpoint, count or per-edge frame is assumed. -/
theorem admitted_evlis_prep_three_prefix {Protected : Address → Prop}
    {before : State} {heap : Heap} {next ceiling : Nat} (world : BiosWorld)
    (rep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=227) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      3 before (evlisPrep3 before) world world [] ∧
    FullCore.Steps 3 before (evlisPrep3 before) ∧
    RuntimeCore.Steps 3 before (evlisPrep3 before) ∧
    MachineHeap (evlisPrep3 before) heap next ∧ RuntimeCodeLoaded (evlisPrep3 before) ∧
    (evlisPrep3 before).ip=409 ∧ (evlisPrep3 before).regs .sp=before.regs .sp-2-2 ∧
    loadWord (evlisPrep3 before) .ss ((evlisPrep3 before).regs .sp)=234 := by
  have original := evlis_prep_execution rep code entry cs ss lower upper
  have layout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have firstCode := push_runtime_loaded code layout (.memory ⟨some .bx,some .di,0,.ds⟩) 2
  have secondCode : RuntimeCodeLoaded (evlisPrep2 before) := firstCode
  have ips : (evlisPrep1 before).ip=229 ∧ (evlisPrep2 before).ip=231 := by
    evlis_prep_simp
    rw [entry]
    decide
  have first : FullCore.step before=some (evlisPrep1 before) := by
    apply FullCore.runtime_step_window
      (instruction := .core (.push (.memory ⟨some .bx,some .di,0,.ds⟩)))
      (length := 2) code 227 2 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (evlisPrep1 before)=some (evlisPrep2 before) := by
    apply FullCore.runtime_step_window
      (instruction := .core (.mov (.reg .ax) (.memory ⟨some .di,none,0,.ds⟩)))
      (length := 2) firstCode 229 2 ips.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have third : FullCore.step (evlisPrep2 before)=some (evlisPrep3 before) := by
    apply FullCore.runtime_step_window
      (instruction := .core (.callRelative (BitVec.ofNat 16 175)))
      (length := 3) secondCode 231 3 ips.2 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have firstSp : (evlisPrep1 before).regs .sp=before.regs .sp-2 := rfl
  have secondSp : (evlisPrep2 before).regs .sp=before.regs .sp-2 := rfl
  have decreased : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have active0 : ¬ceiling<(before.regs .sp).toNat := Nat.not_lt_of_ge bounded
  have active1 : ¬ceiling<((evlisPrep1 before).regs .sp).toNat := by
    rw [firstSp,decreased]
    omega
  have active2 : ¬ceiling<((evlisPrep2 before).regs .sp).toNat := by
    rw [secondSp,decreased]
    omega
  have lift : ∀ {st out : State}, FullCore.step st=some out → RuntimeCore.Step st out := by
    intro st out step
    exact ⟨false,RuntimeCore.base_step_auxiliary (LogicCore.base_step_all_choices step false)⟩
  have frames := evlis_prep_three_adjacent_frames entry ss lower upper
  have actualPrefix : AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      3 before (evlisPrep3 before) world world [] :=
    .cpu active0 (lift first) frames.1 (.cpu active1 (lift second) frames.2.1
      (.cpu active2 (lift third) frames.2.2.1 (.zero _ _)))
  have runtime : RuntimeCore.Steps 3 before (evlisPrep3 before) :=
    .succ (lift first) (.succ (lift second) (.succ (lift third) (.zero _)))
  exact ⟨actualPrefix,original.1,runtime,original.2.2.1,original.2.2.2.1,
    original.2.2.2.2.1,frames.2.2.2.1,frames.2.2.2.2⟩

end SectorLisp.X86.FirmwareAdmittedEvlisPrepPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisPrepPrefixDraft.admitted_evlis_prep_three_prefix
