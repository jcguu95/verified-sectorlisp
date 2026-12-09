import SectorLisp.X86.EvconUniformRuntimeBios
import SectorLisp.X86.AdmittedFullCorePrefixKernelCheck
import SectorLisp.X86.ContextualCpuFrameKernelCheck
import SectorLisp.X86.AdmittedPrefixAppendKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEvconPredicateCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareCpuWriteFrameDraft FirmwareAdmittedFullCpuHeadDraft

/- Genuine PUSH390/MOV391/LODSW393/CALL394. Original resource room
supplies the bounds; every store and actual instruction is derived before
the callee is used. No successful machine execution is a hypothesis. -/
private theorem current_evcon_four {Protected : Address → Prop} {before : State}
    {heap : Heap} {next : Nat} (rep : MachineHeap before heap next)
    (code : RuntimeCodeLoaded before) (entry : before.ip=390)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (world : BiosWorld) :
    FullCore.Steps 4 before (evconPrep4 before) ∧
    AdmittedBiosPrefix Protected
      (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      4 before (evconPrep4 before) world world [] := by
  have firstNat : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have sp1 : (evconPrep1 before).regs .sp=before.regs .sp-2 := rfl
  have sp2 : (evconPrep2 before).regs .sp=before.regs .sp-2 := rfl
  have sp3 : (evconPrep3 before).regs .sp=before.regs .sp-2 := rfl
  have secondNat : ((evconPrep3 before).regs .sp-2).toNat=
      ((evconPrep3 before).regs .sp).toNat-2 :=
    word_decrement_toNat ((evconPrep3 before).regs .sp) 2
      (by rw [sp3,firstNat]; omega)
  have layout := stack_decrement_layout cs ss 2 (by omega) upper
  have c1 : RuntimeCodeLoaded (evconPrep1 before) :=
    push_runtime_loaded code layout (.reg .di) 1
  have c2 : RuntimeCodeLoaded (evconPrep2 before) := c1
  have c3 : RuntimeCodeLoaded (evconPrep3 before) := c2
  have i1 : (evconPrep1 before).ip=391 := by
    change before.ip+1=391
    rw [entry]
    rfl
  have i2 : (evconPrep2 before).ip=393 := by
    change before.ip+1+2=393
    rw [entry]
    rfl
  have i3 : (evconPrep3 before).ip=394 := by
    change before.ip+1+2+1=394
    rw [entry]
    rfl
  have f1 : FullCore.step before=some (evconPrep1 before) := by
    change FullCore.step before=some (FullCore.execute (.core (.push (.reg .di))) 1 before)
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .di)))
      (length := 1) code 390 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have f2 : FullCore.step (evconPrep1 before)=some (evconPrep2 before) := by
    change FullCore.step (evconPrep1 before)=some
      (FullCore.execute (.core (.mov (.reg .si) (.memory ⟨some .di,none,0,.ds⟩))) 2 (evconPrep1 before))
    apply FullCore.runtime_step_window
      (instruction := .core (.mov (.reg .si) (.memory ⟨some .di,none,0,.ds⟩)))
      (length := 2) c1 391 2 i1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have f3 : FullCore.step (evconPrep2 before)=some (evconPrep3 before) := by
    change FullCore.step (evconPrep2 before)=some (FullCore.execute .lodsw 1 (evconPrep2 before))
    apply FullCore.runtime_step_window (instruction := .lodsw)
      (length := 1) c2 393 1 i2 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have f4 : FullCore.step (evconPrep3 before)=some (evconPrep4 before) := by
    change FullCore.step (evconPrep3 before)=some
      (FullCore.execute (.core (.callRelative (BitVec.ofNat 16 12))) 3 (evconPrep3 before))
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 12)))
      (length := 3) c3 394 3 i3 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have n1 : RuntimeCore.Step before (evconPrep1 before) :=
    RuntimeCore.base_step_lift ⟨false,LogicCore.base_step_all_choices f1 false⟩
  have n2 : RuntimeCore.Step (evconPrep1 before) (evconPrep2 before) :=
    RuntimeCore.base_step_lift ⟨false,LogicCore.base_step_all_choices f2 false⟩
  have n3 : RuntimeCore.Step (evconPrep2 before) (evconPrep3 before) :=
    RuntimeCore.base_step_lift ⟨false,LogicCore.base_step_all_choices f3 false⟩
  have n4 : RuntimeCore.Step (evconPrep3 before) (evconPrep4 before) :=
    RuntimeCore.base_step_lift ⟨false,LogicCore.base_step_all_choices f4 false⟩
  have outside1 : OutsideInterpreterWriteFrame before (evconPrep1 before) := by
    have frame := store_word_outside (setReg before .sp (before.regs .sp-2)) .ss
      ss (before.regs .sp-2) (before.regs .di) (by rw [firstNat]; omega)
    intro point outside
    exact frame point outside
  have outside2 : OutsideInterpreterWriteFrame (evconPrep1 before) (evconPrep2 before) := by
    intro point outside
    rfl
  have outside3 : OutsideInterpreterWriteFrame (evconPrep2 before) (evconPrep3 before) := by
    intro point outside
    rfl
  have outside4 : OutsideInterpreterWriteFrame (evconPrep3 before) (evconPrep4 before) := by
    have ss3 : (evconPrep3 before).segments .ss=0x7c0 := ss
    have frame := store_word_outside
      (setReg (evconPrep3 before) .sp ((evconPrep3 before).regs .sp-2)) .ss ss3
      ((evconPrep3 before).regs .sp-2) ((evconPrep3 before).ip+3)
      (by rw [secondNat,sp3,firstNat]; omega)
    intro point outside
    exact frame point outside
  refine ⟨.succ f1 (.succ f2 (.succ f3 (.succ f4 (.zero _)))),?_⟩
  exact .cpu (by omega) n1 outside1
    (.cpu (by change ¬ (before.regs .sp).toNat<((evconPrep1 before).regs .sp).toNat; rw [sp1,firstNat]; omega) n2 outside2
      (.cpu (by change ¬ (before.regs .sp).toNat<((evconPrep2 before).regs .sp).toNat; rw [sp2,firstNat]; omega) n3 outside3
        (.cpu (by change ¬ (before.regs .sp).toNat<((evconPrep3 before).regs .sp).toNat; rw [sp3,firstNat]; omega) n4 outside4 (.zero _ _))))

theorem admitted_evcon_predicate_original_entry
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : State}
    {limit predicateReserve continuationReserve : Nat} {clauses clause rest test payload environment : Ptr}
    (parent : RuntimeEvconEntry semantic before limit
      (AssemblyConcrete.evconStackReserve predicateReserve continuationReserve) clauses environment)
    (clausesCell : AssemblyLisp.fetch semantic.eval clauses=some (clause,rest))
    (clauseCell : AssemblyLisp.fetch semantic.eval clause=some (test,payload))
    (initial : Compatible before semantic.eval.world) :
    FullCore.Steps 4 before (evconPrep4 before) ∧
    AdmittedBiosPrefix Protected
      (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      4 before (evconPrep4 before) semantic.eval.world semantic.eval.world [] ∧
    EvconPredicatePre semantic.eval before (evconPrep4 before) clauses test ∧
    RuntimeEvalEntry semantic (evconPrep4 before) limit predicateReserve test environment ∧
    Compatible (evconPrep4 before) semantic.eval.world := by
  have bounds := AssemblyConcrete.evcon_stack_reserve_bounds predicateReserve continuationReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  have native := current_evcon_four (Protected := Protected) parent.representation.runtime.evaluation.heap
    parent.code parent.entry parent.cs parent.ss floor.1 parent.room.upper semantic.eval.world
  have setup := evcon_predicate_runtime_spare_bios parent.representation clausesCell clauseCell
    parent.clausesWord parent.code parent.entry parent.cs parent.ss
    floor.1 parent.room.upper floor.2.2 floor.2.1
  have actualEntry := evcon_predicate_post_runtime_call_entry parent.toRuntimeCallPre setup.2.2.1 setup.2.1
  exact ⟨native.1,native.2,setup.2.1,actualEntry,native.2.compatible transport initial⟩

end SectorLisp.X86.FirmwareAdmittedEvconPredicateCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvconPredicateCurrentDraft.admitted_evcon_predicate_original_entry
