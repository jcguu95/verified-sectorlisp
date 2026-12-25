import SectorLisp.X86.KeyboardContextTransportKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardSiteProgress
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft

def nextSite : Site → Site
  | .inc_sp_0 => .inc_sp_1
  | .inc_sp_1 => .push_cs
  | .push_cs => .pop_private_ds
  | .pop_private_ds => .save_si
  | .save_si => .load_cursor
  | .load_cursor => .load_input_segment
  | .load_input_segment => .push_input_segment
  | .push_input_segment => .pop_input_ds
  | .pop_input_ds => .load_key
  | .load_key => .push_private_cs
  | .push_private_cs => .pop_private_ds_after_key
  | .pop_private_ds_after_key => .save_cursor
  | .save_cursor => .save_key
  | .save_key => .restore_si
  | .restore_si => .load_return_ip
  | .load_return_ip => .push_return_ip
  | .push_return_ip => .restore_key
  | .restore_key => .inc_sp_2
  | .inc_sp_2 => .inc_sp_3
  | .inc_sp_3 => .restore_ds
  | .restore_ds => .dec_sp_0
  | .dec_sp_0 => .dec_sp_1
  | .dec_sp_1 => .dec_sp_2
  | .dec_sp_2 => .dec_sp_3
  | .dec_sp_3 => .iret
  | .iret => .iret

/-- Any actual decoded non-IRET handler instruction advances to the next exact
site and preserves CS/SS, including all architecture AF choices. This is an
instruction fact; memory/DS/stack invariants remain separate duties. -/
theorem site_step {before out : State} (loaded : HandlerCodeLoaded before.memory)
    (cs : before.segments .cs=keyboardSegment) (site : Site)
    (entry : before.ip=BitVec.ofNat 16 (siteOffset site))
    (actual : ArchitectureCore.Step before out) (notIret : site≠.iret) :
    out.ip=BitVec.ofNat 16 (siteOffset (nextSite site)) ∧
      out.segments .cs=before.segments .cs ∧ out.segments .ss=before.segments .ss := by
  obtain ⟨instruction,length,decoded,action⟩:=actual
  have same:=Option.some.inj ((handler_site_decode loaded cs site entry).symm.trans decoded)
  rcases Prod.mk.inj same with ⟨rfl,rfl⟩
  cases site with
  | inc_sp_0 =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 1
      rw [entry];rfl
  | inc_sp_1 =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 2
      rw [entry];rfl
  | push_cs =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 3
      rw [entry];rfl
  | pop_private_ds =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 4
      rw [entry];rfl
  | save_si =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 4=BitVec.ofNat 16 8
      rw [entry];rfl
  | load_cursor =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 4=BitVec.ofNat 16 12
      rw [entry];rfl
  | load_input_segment =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 3=BitVec.ofNat 16 15
      rw [entry];rfl
  | push_input_segment =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 16
      rw [entry];rfl
  | pop_input_ds =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 17
      rw [entry];rfl
  | load_key =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 18
      rw [entry];rfl
  | push_private_cs =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 19
      rw [entry];rfl
  | pop_private_ds_after_key =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 20
      rw [entry];rfl
  | save_cursor =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 4=BitVec.ofNat 16 24
      rw [entry];rfl
  | save_key =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 4=BitVec.ofNat 16 28
      rw [entry];rfl
  | restore_si =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 4=BitVec.ofNat 16 32
      rw [entry];rfl
  | load_return_ip =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 3=BitVec.ofNat 16 35
      rw [entry];rfl
  | push_return_ip =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 36
      rw [entry];rfl
  | restore_key =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 4=BitVec.ofNat 16 40
      rw [entry];rfl
  | inc_sp_2 =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 41
      rw [entry];rfl
  | inc_sp_3 =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 42
      rw [entry];rfl
  | restore_ds =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 43
      rw [entry];rfl
  | dec_sp_0 =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 44
      rw [entry];rfl
  | dec_sp_1 =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 45
      rw [entry];rfl
  | dec_sp_2 =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 46
      rw [entry];rfl
  | dec_sp_3 =>
    cases action with
    | base auxiliary =>
      refine ⟨?_,rfl,rfl⟩
      change before.ip+BitVec.ofNat 16 1=BitVec.ofNat 16 47
      rw [entry];rfl
  | iret => exact False.elim (notIret rfl)

end SectorLisp.X86.FirmwareKeyboardSiteProgress
#print axioms SectorLisp.X86.FirmwareKeyboardSiteProgress.site_step
