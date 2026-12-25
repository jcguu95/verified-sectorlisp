import SectorLisp.X86.KeyboardSiteMemoryKernelCheck
import SectorLisp.X86.ContextualFirmwareKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardPhase
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft
open FirmwareKeyboardSiteProgress FirmwareKeyboardSiteMemory FirmwareBoundaryDraft

def NotPopDs (site : Site) : Prop :=
  site≠.pop_private_ds ∧ site≠.pop_input_ds ∧ site≠.pop_private_ds_after_key ∧ site≠.restore_ds

def NotPrivateStore (site : Site) : Prop :=
  site≠.save_si ∧ site≠.save_cursor ∧ site≠.save_key

theorem site_ds {before out : State} (loaded : HandlerCodeLoaded before.memory)
    (cs : before.segments .cs=keyboardSegment) (site : Site)
    (entry : before.ip=BitVec.ofNat 16 (siteOffset site))
    (actual : ArchitectureCore.Step before out) (nonPop : NotPopDs site) :
    out.segments .ds=before.segments .ds := by
  obtain ⟨instruction,length,decoded,action⟩:=actual
  have same:=Option.some.inj ((handler_site_decode loaded cs site entry).symm.trans decoded)
  rcases Prod.mk.inj same with ⟨rfl,rfl⟩
  cases site with
  | inc_sp_0 => cases action;rfl
  | inc_sp_1 => cases action;rfl
  | push_cs => cases action;rfl
  | pop_private_ds => exact False.elim (nonPop.1 rfl)
  | save_si => cases action;rfl
  | load_cursor => cases action;rfl
  | load_input_segment => cases action;rfl
  | push_input_segment => cases action;rfl
  | pop_input_ds => exact False.elim (nonPop.2.1 rfl)
  | load_key => cases action;rfl
  | push_private_cs => cases action;rfl
  | pop_private_ds_after_key => exact False.elim (nonPop.2.2.1 rfl)
  | save_cursor => cases action;rfl
  | save_key => cases action;rfl
  | restore_si => cases action;rfl
  | load_return_ip => cases action;rfl
  | push_return_ip => cases action;rfl
  | restore_key => cases action;rfl
  | inc_sp_2 => cases action;rfl
  | inc_sp_3 => cases action;rfl
  | restore_ds => exact False.elim (nonPop.2.2.2 rfl)
  | dec_sp_0 => cases action;rfl
  | dec_sp_1 => cases action;rfl
  | dec_sp_2 => cases action;rfl
  | dec_sp_3 => cases action;rfl
  | iret => cases action;rfl

/-- Existing actual steps tagged only by absence of an IRET instruction. -/
inductive PlainSteps : Nat → State → State → Prop where
  | zero (before : State) : PlainSteps 0 before before
  | succ {n : Nat} {before middle out : State} :
      ArchitectureCore.decode (fetch before)≠some (.iret,1) → ArchitectureCore.Step before middle →
      PlainSteps n middle out → PlainSteps (n+1) before out

theorem PlainSteps.cpu {n : Nat} {before out : State} (run : PlainSteps n before out) :
    ArchitectureCore.Steps n before out := by
  induction run with
  | zero => exact .zero _
  | succ outside step tail ih => exact .succ step ih

theorem PlainSteps.append {n k : Nat} {before middle out : State}
    (first : PlainSteps n before middle) (second : PlainSteps k middle out) : PlainSteps (n+k) before out := by
  induction first with
  | zero => simpa using second
  | succ outside step tail ih =>
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using PlainSteps.succ outside step (ih second)

theorem PlainSteps.first_body {n : Nat} {entered before out : State}
    (run : PlainSteps n before out) (stopped : OuterIretBoundary entered out) :
    FirmwareUntil (OuterIretBoundary entered) n before out := by
  induction run with
  | zero => exact .zero _ stopped
  | succ outside step tail ih =>
    exact .succ (fun boundary=>outside boundary.2.2) step (ih stopped)

def OrderedSites : List Site → Prop
  | [] => True
  | site::rest => (∀ next,rest.head?=some next → nextSite site=next) ∧ OrderedSites rest

end SectorLisp.X86.FirmwareKeyboardPhase
#print axioms SectorLisp.X86.FirmwareKeyboardPhase.site_ds
#print axioms SectorLisp.X86.FirmwareKeyboardPhase.PlainSteps.cpu
#print axioms SectorLisp.X86.FirmwareKeyboardPhase.PlainSteps.append
#print axioms SectorLisp.X86.FirmwareKeyboardPhase.PlainSteps.first_body
