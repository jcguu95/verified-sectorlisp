import SectorLisp.X86.KeyboardSiteFrameKernelCheck
import SectorLisp.X86.KeyboardSiteTraceKernelCheck
namespace SectorLisp.X86.FirmwareKeyboardPhaseSiteTrace
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft
open FirmwareKeyboardPhase FirmwareKeyboardSiteProgress FirmwareKeyboardSiteMemory FirmwareKeyboardSiteFrame
/-- Convert a finite exact-site actual CPU fragment to a path without IRET.
Non-store fragments allow arbitrary DS; non-pop fragments retain private DS.
No future machine execution or endpoint is supplied beyond the actual CPU path. -/
theorem phase_site_path (mode : Bool) (sites : List Site) {before out : State}
    (loaded : HandlerCodeLoaded before.memory) (cs : before.segments .cs=keyboardSegment)
    (ss : before.segments .ss=0x7c0)
    (start : ∀ site,sites.head?=some site → before.ip=BitVec.ofNat 16 (siteOffset site))
    (ordered : OrderedSites sites) (noIret : ∀ site∈sites,site≠.iret)
    (allowed : ∀ site∈sites,ModeAllowed mode site)
    (ds : mode=true → before.segments .ds=keyboardSegment)
    (actual : ArchitectureCore.Steps sites.length before out) :
    FirmwareKeyboardSiteTrace.SitePath sites before out ∧ HandlerCodeLoaded out.memory ∧
      out.segments .cs=keyboardSegment ∧ out.segments .ss=0x7c0 ∧
      (mode=true → out.segments .ds=keyboardSegment) ∧ Frame before out := by
  induction sites generalizing before with
  | nil =>
    cases actual
    exact ⟨.nil _,loaded,cs,ss,ds,Frame.refl _⟩
  | cons site sites ih =>
    cases actual with
    | @succ n before middle out step tail =>
      have entry:=start site rfl
      have notIret:=noIret site (by simp)
      have privateDs : site=.save_si ∨ site=.save_cursor ∨ site=.save_key → before.segments .ds=keyboardSegment := by
        intro store
        by_cases active : mode=true
        · exact ds active
        · have excluded : NotPrivateStore site := by simpa [ModeAllowed,active] using allowed site (by simp)
          rcases store with equal | equal | equal
          · exact False.elim (excluded.1 equal)
          · exact False.elim (excluded.2.1 equal)
          · exact False.elim (excluded.2.2 equal)
      have memory:=site_code loaded cs ss site entry privateDs step notIret
      have progress:=site_step loaded cs site entry step notIret
      have nextCs:=progress.2.1.trans cs
      have nextSs:=progress.2.2.trans ss
      have nextDs : mode=true → middle.segments .ds=keyboardSegment := by
        intro active
        have nonPop : NotPopDs site := by simpa [ModeAllowed,active] using allowed site (by simp)
        exact (site_ds loaded cs site entry step nonPop).trans (ds active)
      have nextStart : ∀ next,sites.head?=some next → middle.ip=BitVec.ofNat 16 (siteOffset next) := by
        intro next found
        rw [←ordered.1 next found]
        exact progress.1
      obtain ⟨plain,code,finalCs,finalSs,finalDs,frame⟩:=ih memory nextCs nextSs nextStart ordered.2
        (fun next member=>noIret next (by simp [member]))
        (fun next member=>allowed next (by simp [member])) nextDs tail
      obtain ⟨instruction,length,selected,action⟩:=step
      have pair:=Option.some.inj ((handler_site_decode loaded cs site entry).symm.trans selected)
      rcases Prod.mk.inj pair with ⟨rfl,rfl⟩
      exact ⟨.cons (handler_site_decode loaded cs site entry) action plain,code,finalCs,finalSs,finalDs,
        Frame.trans (site_frame loaded cs site entry ⟨_,_,selected,action⟩ notIret) frame⟩

end SectorLisp.X86.FirmwareKeyboardPhaseSiteTrace
#print axioms SectorLisp.X86.FirmwareKeyboardPhaseSiteTrace.phase_site_path
