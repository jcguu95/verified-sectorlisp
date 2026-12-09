import SectorLisp.X86.AdmittedTraceCutKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedCutDraft

open ContextualFirmwareDesignDraft

/- SOURCE_ONLY_UNCOMPILED. Two nonstopping prefixes can be composed without
   inventing an endpoint halt; original guards and admitted calls are kept. -/

/-- Append the actual dispatch prefix and actual call-setup prefix at the
same parent halt. This retains both event lists, worlds and step counts. -/
theorem AdmittedBiosPrefix.append_prefix {Protected : Address → Prop} {halt : State → Prop}
    {n m : Nat} {before middle out : State} {world next after : BiosWorld}
    {firstEvents secondEvents : List BiosEvent}
    (first : AdmittedBiosPrefix Protected halt n before middle world next firstEvents)
    (second : AdmittedBiosPrefix Protected halt m middle out next after secondEvents) :
    AdmittedBiosPrefix Protected halt (n+m) before out world after (firstEvents++secondEvents) := by
  induction first with
  | zero before world => simpa only [Nat.zero_add,List.nil_append] using second
  | cpu active step frame tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      AdmittedBiosPrefix.cpu active step frame (ih second)
  | service active call tail ih =>
    simpa only [Nat.add_assoc,List.cons_append] using
      AdmittedBiosPrefix.service active call (ih second)

end SectorLisp.X86.FirmwareAdmittedCutDraft

#print axioms SectorLisp.X86.FirmwareAdmittedCutDraft.AdmittedBiosPrefix.append_prefix
