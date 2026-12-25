import SectorLisp.X86.KeyboardProtectedMemoryKernelCheck
import SectorLisp.X86.KeyboardPhaseConversionKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardPhaseProtected
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardPhase
open FirmwareKeyboardSiteProgress FirmwareKeyboardSiteMemory FirmwareKeyboardProtectedMemory

/-- Convert a finite exact-site actual CPU fragment to a path without IRET.
Non-store fragments allow arbitrary DS; non-pop fragments retain private DS.
No future machine execution or endpoint is supplied beyond the actual CPU path. -/
theorem phase_protected (mode : Bool) (sites : List Site) {before out : State}
    (loaded : HandlerCodeLoaded before.memory) (cs : before.segments .cs=keyboardSegment)
    (ss : before.segments .ss=0x7c0)
    (start : ∀ site,sites.head?=some site → before.ip=BitVec.ofNat 16 (siteOffset site))
    (ordered : OrderedSites sites) (noIret : ∀ site∈sites,site≠.iret)
    (allowed : ∀ site∈sites,ModeAllowed mode site)
    (ds : mode=true → before.segments .ds=keyboardSegment)
    (actual : ArchitectureCore.Steps sites.length before out) :
    PlainSteps sites.length before out ∧ HandlerCodeLoaded out.memory ∧
      out.segments .cs=keyboardSegment ∧ out.segments .ss=0x7c0 ∧
      (mode=true → out.segments .ds=keyboardSegment) ∧
      (∀ point,SafePoint point → out.memory point=before.memory point) := by
  induction sites generalizing before with
  | nil =>
    cases actual
    exact ⟨.zero _,loaded,cs,ss,ds,fun _ _=>rfl⟩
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
      have byteFrame := fun point safe=>site_memory loaded cs ss site entry privateDs step notIret point safe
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
      obtain ⟨plain,code,finalCs,finalSs,finalDs,finalMemory⟩:=ih memory nextCs nextSs nextStart ordered.2
        (fun next member=>noIret next (by simp [member]))
        (fun next member=>allowed next (by simp [member])) nextDs tail
      have outside : ArchitectureCore.decode (fetch before)≠some (.iret,1) := by
        intro bad
        have equal:=Option.some.inj ((handler_site_decode loaded cs site entry).symm.trans bad)
        exact site_not_iret site notIret (congrArg Prod.fst equal)
      exact ⟨.succ outside step plain,code,finalCs,finalSs,finalDs,
        fun point safe=>(finalMemory point safe).trans (byteFrame point safe)⟩

end SectorLisp.X86.FirmwareKeyboardPhaseProtected
#print axioms SectorLisp.X86.FirmwareKeyboardPhaseProtected.phase_protected
