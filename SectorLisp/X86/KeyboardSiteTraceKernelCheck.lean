import SectorLisp.X86.KeyboardActionDataKernelCheck
import SectorLisp.X86.ContextualFirmwareKernelCheck
import SectorLisp.X86.KeyboardPhaseConversionKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardSiteTrace
open FirmwareKeyboardProgramDraft FirmwareKeyboardActionData
open FirmwareBoundaryDraft FirmwareKeyboardPhase

/-- A labelled path of actual decoded actions; no interpreter result is present. -/
inductive SitePath : List Site → State → State → Prop where
  | nil (st : State) : SitePath [] st st
  | cons {site : Site} {sites : List Site} {before middle out : State}
      (decoded : ArchitectureCore.decode (fetch before)=some (siteInstruction site,siteLength site))
      (action : ArchitectureCore.Action (siteInstruction site) (siteLength site) before middle)
      (tail : SitePath sites middle out) : SitePath (site::sites) before out

theorem SitePath.append {sites rest : List Site} {before middle out : State}
    (first : SitePath sites before middle) (second : SitePath rest middle out) :
    SitePath (sites++rest) before out := by
  induction first with
  | nil => exact second
  | cons decoded action tail ih => exact .cons decoded action (ih second)

theorem fetch_data {before other : State} (equal : DataState before=DataState other) :
    fetch before=fetch other := by
  simp only [DataState,Prod.mk.injEq] at equal
  rcases equal with ⟨regs,segments,ip,memory,direction⟩
  unfold fetch
  rw [segments,ip,memory]

theorem boundary_data {entered before other : State} (equal : DataState before=DataState other) :
    OuterIretBoundary entered before ↔ OuterIretBoundary entered other := by
  have parts:=equal
  simp only [DataState,Prod.mk.injEq] at parts
  rcases parts with ⟨regs,segments,ip,memory,direction⟩
  unfold OuterIretBoundary
  rw [regs,segments,fetch_data equal]

/-- Compare a complete actual non-IRET labelled path with ANY actual path to
its first outer IRET. Every status-flag choice remains in the architecture.
The comparison derives the same count and observed endpoint; no endpoint or
private-cursor equality is assumed for the second path. -/
theorem first_iret_comparison {sites : List Site} {entered before out : State}
    (path : SitePath sites before out) (nonIret : ∀ site∈sites,site≠.iret)
    (stopped : OuterIretBoundary entered out) {other final : State} {count : Nat}
    (actual : FirmwareUntil (OuterIretBoundary entered) count other final)
    (equal : DataState before=DataState other) : count=sites.length ∧ DataState out=DataState final := by
  induction path generalizing count other with
  | nil before =>
    have stoppedOther:=(boundary_data equal).mp stopped
    cases actual with
    | zero => exact ⟨rfl,equal⟩
    | succ outside step tail => exact False.elim (outside stoppedOther)
  | @cons site sites before middle out decoded action tail ih =>
    have notIret:=nonIret site (by simp)
    cases actual with
    | zero other stoppedOther =>
      have here:=(boundary_data equal).mpr stoppedOther
      have pair:=Option.some.inj (decoded.symm.trans here.2.2)
      exact False.elim (site_not_iret site notIret (congrArg Prod.fst pair))
    | @succ n other next final outside step remaining =>
      obtain ⟨instruction,length,selected,nextAction⟩:=step
      have chosen : ArchitectureCore.decode (fetch other)=some (siteInstruction site,siteLength site) := by
        rw [←fetch_data equal]
        exact decoded
      have pair:=Option.some.inj (chosen.symm.trans selected)
      rcases Prod.mk.inj pair with ⟨rfl,rfl⟩
      have nextEqual:=site_actions_congr site equal action nextAction
      have result:=ih (fun next member=>nonIret next (by simp [member])) stopped remaining nextEqual
      exact ⟨by simpa using congrArg (fun k : Nat=>k+1) result.1,result.2⟩

end SectorLisp.X86.FirmwareKeyboardSiteTrace
#print axioms SectorLisp.X86.FirmwareKeyboardSiteTrace.first_iret_comparison
