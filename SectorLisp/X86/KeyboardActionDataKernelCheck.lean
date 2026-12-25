import SectorLisp.X86.KeyboardSiteProgressKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardActionData
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft

/-- Actual registers, segments, instruction pointer, RAM and direction bit.
Arithmetic status flags remain in the full machine model; this projection is
used only to compare handler paths whose instructions do not branch on them. -/
def DataState (st : State) := (st.regs,st.segments,st.ip,st.memory,st.flags.direction)

/-- All AF choices at the same decoded keyboard site produce the same
observed data. This does not equate complete architectural flag states. -/
theorem site_action_data {before left right : State} (site : Site)
    (a : ArchitectureCore.Action (siteInstruction site) (siteLength site) before left)
    (b : ArchitectureCore.Action (siteInstruction site) (siteLength site) before right) :
    DataState left=DataState right := by
  cases site <;> cases a <;> cases b <;> rfl

def siteData (site : Site) (st : State) :=
  match siteInstruction site with
  | .base instruction => DataState (RuntimeCore.execute false instruction (siteLength site) st)
  | .iret => DataState (iretData st)
  | .interrupt _ => DataState st

/-- Changing status flags while retaining DF cannot change a keyboard site's
observed data. The original flags remain in the architecture, unmodified. -/
theorem site_data_flags (site : Site) (before : State) (flags : Flags)
    (direction : flags.direction=before.flags.direction) :
    siteData site {before with flags:=flags}=siteData site before := by
  cases before with
  | mk regs segments ip original memory =>
    cases original
    cases flags
    simp only at direction
    cases direction
    cases site <;> rfl

theorem site_data_congr (site : Site) {before other : State}
    (equal : DataState before=DataState other) : siteData site before=siteData site other := by
  cases before with
  | mk regs segments ip original memory =>
    cases other with
    | mk otherRegs otherSegments otherIp otherFlags otherMemory =>
      simp only [DataState,Prod.mk.injEq] at equal
      rcases equal with ⟨rfl,rfl,rfl,rfl,direction⟩
      exact (site_data_flags site ⟨regs,segments,ip,original,memory⟩ otherFlags direction.symm).symm

theorem site_action_canonical {before out : State} (site : Site)
    (action : ArchitectureCore.Action (siteInstruction site) (siteLength site) before out) :
    DataState out=siteData site before := by
  cases site <;> cases action <;> rfl

/-- Two actual actions at the same keyboard site retain equal observed data
from equal incoming data. Full status flags can differ; no trace endpoint or
private-cursor equality is supplied as a premise. -/
theorem site_actions_congr {before other left right : State} (site : Site)
    (equal : DataState before=DataState other)
    (a : ArchitectureCore.Action (siteInstruction site) (siteLength site) before left)
    (b : ArchitectureCore.Action (siteInstruction site) (siteLength site) other right) :
    DataState left=DataState right :=
  (site_action_canonical site a).trans ((site_data_congr site equal).trans (site_action_canonical site b).symm)

end SectorLisp.X86.FirmwareKeyboardActionData
#print axioms SectorLisp.X86.FirmwareKeyboardActionData.site_action_data

#print axioms SectorLisp.X86.FirmwareKeyboardActionData.site_data_flags

#print axioms SectorLisp.X86.FirmwareKeyboardActionData.site_actions_congr
