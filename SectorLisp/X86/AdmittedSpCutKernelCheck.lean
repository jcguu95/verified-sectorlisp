import SectorLisp.X86.AdmittedTraceCutKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedSpCutDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE-ONLY draft; no kernel check has been run.
   All cuts and compatibility facts refer to the original admitted trace.
   The endpoint condition is derived from that trace, not supplied as an
   expected machine endpoint or a semantic output assumption. -/

/-- Every admitted first-stop trace ends at its own halt predicate. CPU and
service induction retain the same endpoint without examining any call body. -/
theorem admitted_until_stopped {Protected : Address → Prop} {halt : State → Prop}
    {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (run : AdmittedBiosUntil Protected halt count before out world after events) : halt out := by
  induction run with
  | done stopped => exact stopped
  | cpu active step frame tail ih => exact ih
  | service active call tail ih => exact ih

/-- A lower child SP ceiling is reached by the original parent's stopping
endpoint. Cut at the child's first actual boundary, preserving the original
parent guards and suffix. The SAME transport carries initial compatibility
through that guarded prefix to the actual cut state and actual next world. -/
theorem admitted_first_sp_cut_compatible {Compatible : State → BiosWorld → Prop}
    {Protected : Address → Prop} {childCeiling parentCeiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (ceilings : childCeiling≤parentCeiling)
    (transport : AdmittedCompatibleTransport Compatible Protected)
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => parentCeiling<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ (prefixCount remaining : Nat) (middle : State) (next : BiosWorld)
      (prefixEvents tailEvents : List BiosEvent),
      count=prefixCount+remaining ∧ events=prefixEvents++tailEvents ∧
      AdmittedBiosUntil Protected (fun current => childCeiling<(current.regs .sp).toNat)
        prefixCount before middle world next prefixEvents ∧
      AdmittedBiosPrefix Protected (fun current => parentCeiling<(current.regs .sp).toNat)
        prefixCount before middle world next prefixEvents ∧
      AdmittedBiosUntil Protected (fun current => parentCeiling<(current.regs .sp).toNat)
        remaining middle out next after tailEvents ∧ Compatible middle next := by
  have parentStopped := admitted_until_stopped run
  have childEndpoint : childCeiling<(out.regs .sp).toNat := by omega
  obtain ⟨prefixCount,remaining,middle,next,prefixEvents,tailEvents,cost,eventOrder,
      first,guarded,last⟩ := admitted_until_first_cut
        (childHalt := fun current => childCeiling<(current.regs .sp).toNat) run childEndpoint
  have compatible := AdmittedBiosPrefix.compatible transport guarded initial
  exact ⟨prefixCount,remaining,middle,next,prefixEvents,tailEvents,cost,eventOrder,
    first,guarded,last,compatible⟩

end SectorLisp.X86.FirmwareAdmittedSpCutDraft

#print axioms SectorLisp.X86.FirmwareAdmittedSpCutDraft.admitted_until_stopped
#print axioms SectorLisp.X86.FirmwareAdmittedSpCutDraft.admitted_first_sp_cut_compatible

namespace SectorLisp.X86.FirmwareAdmittedObservedLiftsDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY_UNCOMPILED. These one-way lifts reuse established raw
   observed results, including unconditional pure primitive cases.
   They do not turn admitted child IHs into raw IHs or construct first returns. -/

theorem admitted_runtime_eval_observed_of_raw
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input output : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
    {expression environment result : Ptr} {events : List BiosEvent}
    (rawGoal : RuntimeEvalObservedGoal input output limit reserve expression environment result events) :
    AdmittedRuntimeEvalObservedGoal Compatible Protected input output limit reserve expression environment result events := by
  intro before entry invariant initial count actual next actualEvents observed
  obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ :=
    rawGoal before entry invariant count actual next actualEvents (admitted_until_erases observed)
  exact ⟨post,spare,eventSound,worldSound,cpu,bios,
    admitted_until_compatible_new transport observed initial⟩

theorem admitted_runtime_evlis_observed_of_raw
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input output : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
    {arguments environment result : Ptr} {events : List BiosEvent}
    (rawGoal : RuntimeEvlisObservedGoal input output limit reserve arguments environment result events) :
    AdmittedRuntimeEvlisObservedGoal Compatible Protected input output limit reserve arguments environment result events := by
  intro before entry invariant initial count actual next actualEvents observed
  obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ :=
    rawGoal before entry invariant count actual next actualEvents (admitted_until_erases observed)
  exact ⟨post,spare,eventSound,worldSound,cpu,bios,
    admitted_until_compatible_new transport observed initial⟩

theorem admitted_runtime_evcon_observed_of_raw
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input output : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
    {clauses environment result : Ptr} {events : List BiosEvent}
    (rawGoal : RuntimeEvconObservedGoal input output limit reserve clauses environment result events) :
    AdmittedRuntimeEvconObservedGoal Compatible Protected input output limit reserve clauses environment result events := by
  intro before entry invariant initial count actual next actualEvents observed
  obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ :=
    rawGoal before entry invariant count actual next actualEvents (admitted_until_erases observed)
  exact ⟨post,spare,eventSound,worldSound,cpu,bios,
    admitted_until_compatible_new transport observed initial⟩

theorem admitted_runtime_apply_observed_of_raw
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input output : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
    {function arguments environment result : Ptr} {events : List BiosEvent}
    (rawGoal : RuntimeApplyObservedGoal input output limit reserve function arguments environment result events) :
    AdmittedRuntimeApplyObservedGoal Compatible Protected input output limit reserve function arguments environment result events := by
  intro before entry invariant initial count actual next actualEvents observed
  obtain ⟨post,spare,eventSound,worldSound,cpu,bios⟩ :=
    rawGoal before entry invariant count actual next actualEvents (admitted_until_erases observed)
  exact ⟨post,spare,eventSound,worldSound,cpu,bios,
    admitted_until_compatible_new transport observed initial⟩

end SectorLisp.X86.FirmwareAdmittedObservedLiftsDraft

#print axioms SectorLisp.X86.FirmwareAdmittedObservedLiftsDraft.admitted_runtime_eval_observed_of_raw
#print axioms SectorLisp.X86.FirmwareAdmittedObservedLiftsDraft.admitted_runtime_evlis_observed_of_raw
#print axioms SectorLisp.X86.FirmwareAdmittedObservedLiftsDraft.admitted_runtime_evcon_observed_of_raw
#print axioms SectorLisp.X86.FirmwareAdmittedObservedLiftsDraft.admitted_runtime_apply_observed_of_raw
