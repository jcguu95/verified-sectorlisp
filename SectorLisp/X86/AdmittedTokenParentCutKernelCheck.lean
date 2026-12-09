import SectorLisp.X86.AdmittedTraceCutKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedTokenParentCutDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY / UNCOMPILED. This isolates the actual first IP118 boundary
or an earlier parent stop. It never supplies IP118 as an endpoint premise and
does not conclude that the second alternative is impossible. -/
private theorem actual_parent_stopped {Protected : Address → Prop} {halt : State → Prop}
    {count : Nat} {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    (run : AdmittedBiosUntil Protected halt count before out world after events) : halt out := by
  induction run with
  | done stopped => exact stopped
  | cpu active step frame tail ih => exact ih
  | service active call tail ih => exact ih

theorem admitted_parent_first_ip118_or_stop_cut
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {original before out : State} {count : Nat} {world after : BiosWorld} {events : List BiosEvent}
    (initial : Compatible before world)
    (run : AdmittedBiosUntil Protected
      (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
      count before out world after events) :
    ∃ prefixCount remaining middle next prefixEvents tailEvents,
      count=prefixCount+remaining ∧ events=prefixEvents++tailEvents ∧
      AdmittedBiosUntil Protected
        (fun current => current.ip=118 ∨ (original.regs .sp).toNat<(current.regs .sp).toNat)
        prefixCount before middle world next prefixEvents ∧
      AdmittedBiosPrefix Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        prefixCount before middle world next prefixEvents ∧
      AdmittedBiosUntil Protected
        (fun current => (original.regs .sp).toNat<(current.regs .sp).toNat)
        remaining middle out next after tailEvents ∧
      Compatible middle next ∧
      (middle.ip=118 ∨ (original.regs .sp).toNat<(middle.regs .sp).toNat) := by
  have stopped := actual_parent_stopped run
  obtain ⟨prefixCount,remaining,middle,next,prefixEvents,tailEvents,cost,eventOrder,
      first,guarded,tail⟩ := admitted_until_first_cut
      (childHalt := fun current => current.ip=118 ∨ (original.regs .sp).toNat<(current.regs .sp).toNat)
      run (Or.inr stopped :
        out.ip=118 ∨ (original.regs .sp).toNat<(out.regs .sp).toNat)
  exact ⟨prefixCount,remaining,middle,next,prefixEvents,tailEvents,cost,eventOrder,
    first,guarded,tail,guarded.compatible transport initial,actual_parent_stopped first⟩

end SectorLisp.X86.FirmwareAdmittedTokenParentCutDraft

#print axioms SectorLisp.X86.FirmwareAdmittedTokenParentCutDraft.admitted_parent_first_ip118_or_stop_cut
