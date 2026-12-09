import SectorLisp.X86.EvlisMachine
import SectorLisp.X86.AdmittedCpuGcLeafKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEvlisHeadDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCpuHeadDraft

/-- The fetched Evlis site identifies its actual auxiliary and SAME CPU tail. -/
theorem admitted_evlis_until_cpu_head {Protected : Address → Prop}
    {halt : State → Prop} {count : Nat} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : EvlisSite)
    (entry : before.ip=BitVec.ofNat 16 (evlisSiteOffset site)) (active : ¬halt before)
    (run : AdmittedBiosUntil Protected halt count before actual world after events) :
    ∃ auxiliary remaining, count=remaining+1 ∧
      OutsideInterpreterWriteFrame before
        (RuntimeCore.execute auxiliary (evlisSiteInstruction site) (evlisSiteLength site) before) ∧
      AdmittedBiosUntil Protected halt remaining
        (RuntimeCore.execute auxiliary (evlisSiteInstruction site) (evlisSiteLength site) before)
        actual world after events := by
  have recognized := evlis_site_decoded code site entry
  obtain ⟨remaining,middle,cost,step,frame,tail⟩ :=
    admitted_until_runtime_cpu_head recognized active run
  obtain ⟨auxiliary,same⟩ := evlis_site_cases code site entry (ArchitectureCore.base_step_lift step)
  rw [same] at frame tail
  exact ⟨auxiliary,remaining,cost,frame,tail⟩

end SectorLisp.X86.FirmwareAdmittedEvlisHeadDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisHeadDraft.admitted_evlis_until_cpu_head
