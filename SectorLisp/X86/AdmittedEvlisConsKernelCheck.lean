import SectorLisp.X86.EvlisCons
import SectorLisp.X86.AdmittedConsTailKernelCheck
import SectorLisp.X86.AdmittedTraceCutKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEvlisConsDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY / UNCOMPILED. Original saved head, tail result and capacity
   derive the POP endpoint ConsLayout. The sealed Cons6 producer supplies
   its actual two stores and first return; no child completion is an input. -/
theorem admitted_evlis_cons_seven_first_return {Protected : Address → Prop}
    {semantic : AssemblyLisp.EvalState} {before : State} {headValue tailValues : Ptr}
    (world : BiosWorld) (rep : EvalMemoryRep semantic before)
    (savedHead : loadWord before .ss (before.regs .sp)=encodePtr headValue)
    (tailWord : before.regs .ax=encodePtr tailValues)
    (headBound : PtrInHeap semantic.data.next headValue)
    (tailBound : PtrInHeap semantic.data.next tailValues)
    (code : RuntimeCodeLoaded before) (entry : before.ip=239)
    (capacity : semantic.data.next+1<8192) (bx : before.regs .bx=2)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768) :
    AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat+2<(current.regs .sp).toNat)
      7 before (evlisCons before) world world [] ∧
    FullCore.Steps 7 before (evlisCons before) ∧
    ArchitectureCore.Steps 7 before (evlisCons before) ∧
    EvlisConsPost semantic before (evlisCons before) headValue tailValues := by
  have original := evlis_cons_execution rep savedHead tailWord headBound tailBound
    code entry capacity bx cs ss lower upper
  have popRep := evlis_cons_pop_rep rep
  have popCode : RuntimeCodeLoaded (evlisConsPop before) := code
  have popIp : (evlisConsPop before).ip=240 := by
    change before.ip+1=240
    rw [entry]
    rfl
  have popSp : (evlisConsPop before).regs .sp=before.regs .sp+2 := rfl
  have two : (2 : Word).toNat=2 := by decide
  have popNat : ((evlisConsPop before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [popSp]
    simp only [BitVec.toNat_add,two]
    rw [Nat.mod_eq_of_lt (by omega)]
  have layout := machineHeap_cons_layout popRep.heap capacity cs ss bx
    (by rw [popNat]; omega) (by rw [popNat]; omega)
  have popStep : FullCore.step before=some (evlisConsPop before) := by
    apply FullCore.runtime_step_window (instruction := .core (.pop .di))
      (length := 1) code 239 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have runtimePop : RuntimeCore.Step before (evlisConsPop before) :=
    ⟨false,RuntimeCore.base_step_auxiliary (LogicCore.base_step_all_choices popStep false)⟩
  have popFrame : OutsideInterpreterWriteFrame before (evlisConsPop before) := by
    intro point outside
    rfl
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun current => (before.regs .sp).toNat+2<(current.regs .sp).toNat)
      1 before (evlisConsPop before) world world [] :=
    .cpu (by omega) runtimePop popFrame (.zero _ _)
  have consActual := FirmwareAdmittedConsTailDraft.cons_six_admitted_first_return
    (Protected := Protected) layout popCode popIp world
  have tail : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat+2<(current.regs .sp).toNat)
      6 (evlisConsPop before) (cons6 (evlisConsPop before)) world world [] := by
    simpa only [popNat] using consActual.1
  have actual : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat+2<(current.regs .sp).toNat)
      7 before (evlisCons before) world world [] := by
    simpa only [evlisCons,List.nil_append] using actualPrefix.append_until tail
  exact ⟨actual,original.1,original.2.1,original.2.2.1⟩

end SectorLisp.X86.FirmwareAdmittedEvlisConsDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisConsDraft.admitted_evlis_cons_seven_first_return
