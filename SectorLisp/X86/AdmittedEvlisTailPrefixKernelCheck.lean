import SectorLisp.X86.EvlisTailPrelude
import SectorLisp.X86.AdmittedTraceCutKernelCheck
import SectorLisp.X86.AdmittedEvlisTailFramesKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEvlisTailPrefixDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedEvlisTailFrameDraft FirmwareAdmittedCutDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host supplies EvlisTailPrelude,
   AdmittedTraceCutKernelCheck and A77 intrinsic frames r1469a.
   The ceiling includes the actual post-POP P+2. Original returned-head
   SP=Pparent-2 supplies this stage bound; no callee completion is assumed. -/
theorem admitted_evlis_tail_three_prefix {Protected : Address → Prop}
    {before : State} {heap : Heap} {next ceiling : Nat} (world : BiosWorld)
    (rep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=234) (cs : before.segments .cs=0x7c0)
    (ss : before.segments .ss=0x7c0) (lower : 514≤(before.regs .sp).toNat)
    (upper : (before.regs .sp).toNat+3<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling) :
    AdmittedBiosPrefix Protected (fun current => ceiling<(current.regs .sp).toNat)
      3 before (evlisTailPrep3 before) world world [] ∧
    FullCore.Steps 3 before (evlisTailPrep3 before) ∧
    RuntimeCore.Steps 3 before (evlisTailPrep3 before) ∧
    MachineHeap (evlisTailPrep3 before) heap next ∧
    RuntimeCodeLoaded (evlisTailPrep3 before) ∧ (evlisTailPrep3 before).ip=223 ∧
    (evlisTailPrep3 before).regs .sp=before.regs .sp-2 ∧
    loadWord (evlisTailPrep3 before) .ss ((evlisTailPrep3 before).regs .sp)=239 := by
  have original := evlis_tail_prep_execution rep code entry cs ss lower upper
  have firstCode : RuntimeCodeLoaded (evlisTailPrep1 before) := code
  have firstSp : (evlisTailPrep1 before).regs .sp=before.regs .sp+2 := rfl
  have secondSp : (evlisTailPrep2 before).regs .sp=before.regs .sp := by
    evlis_tail_prep_simp
  have pushLayout : StackWordLayout (evlisTailPrep1 before)
      ((evlisTailPrep1 before).regs .sp-2) := by
    refine ⟨cs,ss,?_,?_⟩
    · change 512≤(before.regs .sp+2-2).toNat
      have cancel : before.regs .sp+2-2=before.regs .sp := by
        evlis_tail_prep_simp
      rw [cancel]
      omega
    · change (before.regs .sp+2-2).toNat+1<32768
      have cancel : before.regs .sp+2-2=before.regs .sp := by
        evlis_tail_prep_simp
      rw [cancel]
      omega
  have secondCode := push_runtime_loaded firstCode pushLayout (.reg .ax) 1
  have ips : (evlisTailPrep1 before).ip=235 ∧ (evlisTailPrep2 before).ip=236 := by
    evlis_tail_prep_simp
    rw [entry]
    decide
  have first : FullCore.step before=some (evlisTailPrep1 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.pop .di))
      (length := 1) code 234 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (evlisTailPrep1 before)=some (evlisTailPrep2 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .ax)))
      (length := 1) firstCode 235 1 ips.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have third : FullCore.step (evlisTailPrep2 before)=some (evlisTailPrep3 before) := by
    apply FullCore.runtime_step_window
      (instruction := .core (.callRelative (BitVec.ofNat 16 65520)))
      (length := 3) secondCode 236 3 ips.2 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have two : (2 : Word).toNat=2 := by decide
  have firstNat : ((evlisTailPrep1 before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [firstSp]
    simp only [BitVec.toNat_add,two]
    rw [Nat.mod_eq_of_lt (by omega)]
  have active0 : ¬ceiling<(before.regs .sp).toNat := by omega
  have active1 : ¬ceiling<((evlisTailPrep1 before).regs .sp).toNat := by
    rw [firstNat]
    omega
  have active2 : ¬ceiling<((evlisTailPrep2 before).regs .sp).toNat := by
    rw [secondSp]
    omega
  have lift : ∀ {st out : State}, FullCore.step st=some out → RuntimeCore.Step st out := by
    intro st out step
    exact ⟨false,RuntimeCore.base_step_auxiliary (LogicCore.base_step_all_choices step false)⟩
  have frames := evlis_tail_three_adjacent_frames entry ss lower upper
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => ceiling<(current.regs .sp).toNat)
      3 before (evlisTailPrep3 before) world world [] :=
    .cpu active0 (lift first) frames.1 (.cpu active1 (lift second) frames.2.1
      (.cpu active2 (lift third) frames.2.2.1 (.zero _ _)))
  have runtime : RuntimeCore.Steps 3 before (evlisTailPrep3 before) :=
    .succ (lift first) (.succ (lift second) (.succ (lift third) (.zero _)))
  exact ⟨actualPrefix,original.1,runtime,original.2.2.1,original.2.2.2.1,
    original.2.2.2.2.1,frames.2.2.2.2.2.1,frames.2.2.2.2.2.2⟩

end SectorLisp.X86.FirmwareAdmittedEvlisTailPrefixDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisTailPrefixDraft.admitted_evlis_tail_three_prefix
