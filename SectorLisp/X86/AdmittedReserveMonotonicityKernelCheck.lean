import SectorLisp.X86.RuntimeBudgetResources
import SectorLisp.X86.ContextualFirmwareKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedReserveMonotonicityDraft

/- SOURCE ONLY: an original SAME goal at smaller reserve applies to entries
with larger reserve. The actual state, invariant and initial Compatible are
identical; every witness/observed trace and full post is returned unchanged. -/
private theorem local_runtime_call_pre_reserve_weaken {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit larger smaller : Nat} {environment : Ptr}
    (parent : RuntimeCallPre semantic machine limit larger environment)
    (covered : smaller≤larger) : RuntimeCallPre semantic machine limit smaller environment :=
  ⟨parent.representation,parent.code,parent.cs,parent.ss,parent.es,parent.bx,parent.direction,
    runtime_stack_room_weaken parent.room covered,parent.environmentWord,parent.environmentBound⟩

private theorem local_runtime_eval_entry_reserve_weaken {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit larger smaller : Nat} {expression environment : Ptr}
    (parent : RuntimeEvalEntry semantic machine limit larger expression environment)
    (covered : smaller≤larger) : RuntimeEvalEntry semantic machine limit smaller expression environment :=
  ⟨local_runtime_call_pre_reserve_weaken parent.toRuntimeCallPre covered,parent.entry,parent.expressionWord,parent.expressionBound⟩

private theorem local_runtime_evlis_entry_reserve_weaken {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit larger smaller : Nat} {arguments environment : Ptr}
    (parent : RuntimeEvlisEntry semantic machine limit larger arguments environment)
    (covered : smaller≤larger) : RuntimeEvlisEntry semantic machine limit smaller arguments environment :=
  ⟨local_runtime_call_pre_reserve_weaken parent.toRuntimeCallPre covered,parent.entry,parent.argumentsWord,parent.argumentsBound⟩

private theorem local_runtime_evcon_entry_reserve_weaken {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit larger smaller : Nat} {clauses environment : Ptr}
    (parent : RuntimeEvconEntry semantic machine limit larger clauses environment)
    (covered : smaller≤larger) : RuntimeEvconEntry semantic machine limit smaller clauses environment :=
  ⟨local_runtime_call_pre_reserve_weaken parent.toRuntimeCallPre covered,parent.entry,parent.clausesWord,parent.clausesBound⟩

private theorem local_runtime_apply_entry_reserve_weaken {semantic : AssemblyConcrete.RuntimeEvalState} {machine : State}
    {limit larger smaller : Nat} {function arguments environment : Ptr}
    (parent : RuntimeApplyEntry semantic machine limit larger function arguments environment)
    (covered : smaller≤larger) : RuntimeApplyEntry semantic machine limit smaller function arguments environment :=
  ⟨local_runtime_call_pre_reserve_weaken parent.toRuntimeCallPre covered,parent.entry,parent.functionWord,parent.functionBound,parent.argumentsWord,parent.argumentsBound⟩

theorem admitted_runtime_eval_first_return_goal_reserve_mono
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit smaller larger : Nat}
    {expression environment result : Ptr} {events : List BiosEvent}
    (covered : smaller ≤ larger)
    (goal : SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
      input output limit smaller expression environment result events) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
      input output limit larger expression environment result events := by
  intro before parent invariant initial
  exact goal before (local_runtime_eval_entry_reserve_weaken parent covered) invariant initial

theorem admitted_runtime_eval_observed_goal_reserve_mono
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit smaller larger : Nat}
    {expression environment result : Ptr} {events : List BiosEvent}
    (covered : smaller ≤ larger)
    (goal : SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvalObservedGoal Compatible Protected
      input output limit smaller expression environment result events) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvalObservedGoal Compatible Protected
      input output limit larger expression environment result events := by
  intro before parent invariant initial
  exact goal before (local_runtime_eval_entry_reserve_weaken parent covered) invariant initial

theorem admitted_runtime_eval_first_return_pair_reserve_mono
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit smaller larger : Nat}
    {expression environment result : Ptr} {events : List BiosEvent}
    (covered : smaller ≤ larger)
    (pair : SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
        input output limit smaller expression environment result events ∧
      SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvalObservedGoal Compatible Protected
        input output limit smaller expression environment result events) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
        input output limit larger expression environment result events ∧
      SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvalObservedGoal Compatible Protected
        input output limit larger expression environment result events :=
  ⟨admitted_runtime_eval_first_return_goal_reserve_mono covered pair.1,
    admitted_runtime_eval_observed_goal_reserve_mono covered pair.2⟩

theorem admitted_runtime_evlis_first_return_goal_reserve_mono
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit smaller larger : Nat}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (covered : smaller ≤ larger)
    (goal : SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisFirstReturnGoal Compatible Protected
      input output limit smaller arguments environment result events) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisFirstReturnGoal Compatible Protected
      input output limit larger arguments environment result events := by
  intro before parent invariant initial
  exact goal before (local_runtime_evlis_entry_reserve_weaken parent covered) invariant initial

theorem admitted_runtime_evlis_observed_goal_reserve_mono
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit smaller larger : Nat}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (covered : smaller ≤ larger)
    (goal : SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisObservedGoal Compatible Protected
      input output limit smaller arguments environment result events) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisObservedGoal Compatible Protected
      input output limit larger arguments environment result events := by
  intro before parent invariant initial
  exact goal before (local_runtime_evlis_entry_reserve_weaken parent covered) invariant initial

theorem admitted_runtime_evlis_first_return_pair_reserve_mono
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit smaller larger : Nat}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (covered : smaller ≤ larger)
    (pair : SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisFirstReturnGoal Compatible Protected
        input output limit smaller arguments environment result events ∧
      SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisObservedGoal Compatible Protected
        input output limit smaller arguments environment result events) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisFirstReturnGoal Compatible Protected
        input output limit larger arguments environment result events ∧
      SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisObservedGoal Compatible Protected
        input output limit larger arguments environment result events :=
  ⟨admitted_runtime_evlis_first_return_goal_reserve_mono covered pair.1,
    admitted_runtime_evlis_observed_goal_reserve_mono covered pair.2⟩

theorem admitted_runtime_evcon_first_return_goal_reserve_mono
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit smaller larger : Nat}
    {clauses environment result : Ptr} {events : List BiosEvent}
    (covered : smaller ≤ larger)
    (goal : SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvconFirstReturnGoal Compatible Protected
      input output limit smaller clauses environment result events) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvconFirstReturnGoal Compatible Protected
      input output limit larger clauses environment result events := by
  intro before parent invariant initial
  exact goal before (local_runtime_evcon_entry_reserve_weaken parent covered) invariant initial

theorem admitted_runtime_evcon_observed_goal_reserve_mono
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit smaller larger : Nat}
    {clauses environment result : Ptr} {events : List BiosEvent}
    (covered : smaller ≤ larger)
    (goal : SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvconObservedGoal Compatible Protected
      input output limit smaller clauses environment result events) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvconObservedGoal Compatible Protected
      input output limit larger clauses environment result events := by
  intro before parent invariant initial
  exact goal before (local_runtime_evcon_entry_reserve_weaken parent covered) invariant initial

theorem admitted_runtime_evcon_first_return_pair_reserve_mono
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit smaller larger : Nat}
    {clauses environment result : Ptr} {events : List BiosEvent}
    (covered : smaller ≤ larger)
    (pair : SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvconFirstReturnGoal Compatible Protected
        input output limit smaller clauses environment result events ∧
      SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvconObservedGoal Compatible Protected
        input output limit smaller clauses environment result events) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvconFirstReturnGoal Compatible Protected
        input output limit larger clauses environment result events ∧
      SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeEvconObservedGoal Compatible Protected
        input output limit larger clauses environment result events :=
  ⟨admitted_runtime_evcon_first_return_goal_reserve_mono covered pair.1,
    admitted_runtime_evcon_observed_goal_reserve_mono covered pair.2⟩

theorem admitted_runtime_apply_first_return_goal_reserve_mono
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit smaller larger : Nat}
    {function arguments environment result : Ptr} {events : List BiosEvent}
    (covered : smaller ≤ larger)
    (goal : SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal Compatible Protected
      input output limit smaller function arguments environment result events) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal Compatible Protected
      input output limit larger function arguments environment result events := by
  intro before parent invariant initial
  exact goal before (local_runtime_apply_entry_reserve_weaken parent covered) invariant initial

theorem admitted_runtime_apply_observed_goal_reserve_mono
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit smaller larger : Nat}
    {function arguments environment result : Ptr} {events : List BiosEvent}
    (covered : smaller ≤ larger)
    (goal : SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal Compatible Protected
      input output limit smaller function arguments environment result events) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal Compatible Protected
      input output limit larger function arguments environment result events := by
  intro before parent invariant initial
  exact goal before (local_runtime_apply_entry_reserve_weaken parent covered) invariant initial

theorem admitted_runtime_apply_first_return_pair_reserve_mono
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    {input output : AssemblyConcrete.RuntimeEvalState} {limit smaller larger : Nat}
    {function arguments environment result : Ptr} {events : List BiosEvent}
    (covered : smaller ≤ larger)
    (pair : SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal Compatible Protected
        input output limit smaller function arguments environment result events ∧
      SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal Compatible Protected
        input output limit smaller function arguments environment result events) :
    SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyFirstReturnGoal Compatible Protected
        input output limit larger function arguments environment result events ∧
      SectorLisp.X86.ContextualFirmwareDesignDraft.AdmittedRuntimeApplyObservedGoal Compatible Protected
        input output limit larger function arguments environment result events :=
  ⟨admitted_runtime_apply_first_return_goal_reserve_mono covered pair.1,
    admitted_runtime_apply_observed_goal_reserve_mono covered pair.2⟩

end SectorLisp.X86.FirmwareAdmittedReserveMonotonicityDraft

#print axioms SectorLisp.X86.FirmwareAdmittedReserveMonotonicityDraft.admitted_runtime_eval_first_return_goal_reserve_mono
#print axioms SectorLisp.X86.FirmwareAdmittedReserveMonotonicityDraft.admitted_runtime_eval_observed_goal_reserve_mono
#print axioms SectorLisp.X86.FirmwareAdmittedReserveMonotonicityDraft.admitted_runtime_eval_first_return_pair_reserve_mono
#print axioms SectorLisp.X86.FirmwareAdmittedReserveMonotonicityDraft.admitted_runtime_evlis_first_return_goal_reserve_mono
#print axioms SectorLisp.X86.FirmwareAdmittedReserveMonotonicityDraft.admitted_runtime_evlis_observed_goal_reserve_mono
#print axioms SectorLisp.X86.FirmwareAdmittedReserveMonotonicityDraft.admitted_runtime_evlis_first_return_pair_reserve_mono
#print axioms SectorLisp.X86.FirmwareAdmittedReserveMonotonicityDraft.admitted_runtime_evcon_first_return_goal_reserve_mono
#print axioms SectorLisp.X86.FirmwareAdmittedReserveMonotonicityDraft.admitted_runtime_evcon_observed_goal_reserve_mono
#print axioms SectorLisp.X86.FirmwareAdmittedReserveMonotonicityDraft.admitted_runtime_evcon_first_return_pair_reserve_mono
#print axioms SectorLisp.X86.FirmwareAdmittedReserveMonotonicityDraft.admitted_runtime_apply_first_return_goal_reserve_mono
#print axioms SectorLisp.X86.FirmwareAdmittedReserveMonotonicityDraft.admitted_runtime_apply_observed_goal_reserve_mono
#print axioms SectorLisp.X86.FirmwareAdmittedReserveMonotonicityDraft.admitted_runtime_apply_first_return_pair_reserve_mono
