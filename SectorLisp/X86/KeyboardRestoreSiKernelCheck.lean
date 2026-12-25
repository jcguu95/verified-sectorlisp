import SectorLisp.X86.KeyboardCommitKeyKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardRestoreSi
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardSaveCursorDraft

def restoreSi (before : State) : State :=
  execute (.mov (.reg .si) (privateOperand 258)) 4 before

def loadReturnIp (before : State) : State :=
  RuntimeCore.execute false (.moveWordImmediate .ax 100) 3 (restoreSi before)

/-- The handler restores SI from the actual saved RAM word and loads its
fixed return address. Both instructions preserve memory, segments and flags. -/
theorem restored_ram (before : State) (ds : before.segments .ds=keyboardSegment) :
    (loadReturnIp before).regs .si=read16 before.memory (physical keyboardSegment 258) ∧
    (loadReturnIp before).regs .ax=100 ∧
    (loadReturnIp before).memory=before.memory ∧
    (loadReturnIp before).segments=before.segments ∧
    (loadReturnIp before).flags=before.flags := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  change read16 before.memory (physical (before.segments .ds) 258)=_
  rw [ds]

/-- Exact decoded IP28/IP32 progress follows from the existing loaded
handler, without an assumed completed BIOS service or desired SI value. -/
theorem restore_si_actual {before : State} (loaded : HandlerCodeLoaded before.memory)
    (cs : before.segments .cs=keyboardSegment) (ds : before.segments .ds=keyboardSegment)
    (entry : before.ip=28) :
    ArchitectureCore.Steps 2 before (loadReturnIp before) ∧
    (loadReturnIp before).ip=35 ∧ HandlerCodeLoaded (loadReturnIp before).memory ∧
    (loadReturnIp before).regs .si=read16 before.memory (physical keyboardSegment 258) ∧
    (loadReturnIp before).regs .ax=100 ∧
    (loadReturnIp before).memory=before.memory ∧
    (loadReturnIp before).segments=before.segments ∧
    (loadReturnIp before).flags=before.flags := by
  have first : ArchitectureCore.Step before (restoreSi before) := by
    refine ⟨siteInstruction .restore_si,4,handler_site_decode loaded cs .restore_si entry,?_⟩
    exact ArchitectureCore.Action.base false (.base (.base (.core
      (.mov (.reg .si) (privateOperand 258))))) 4 before
  have middle : (restoreSi before).ip=32 := by
    change before.ip+4=32
    rw [entry];rfl
  have second : ArchitectureCore.Step (restoreSi before) (loadReturnIp before) := by
    have middleLoaded : HandlerCodeLoaded (restoreSi before).memory := loaded
    have middleCs : (restoreSi before).segments .cs=keyboardSegment := cs
    refine ⟨siteInstruction .load_return_ip,3,handler_site_decode middleLoaded middleCs .load_return_ip middle,?_⟩
    exact ArchitectureCore.Action.base false (.moveWordImmediate .ax 100) 3 (restoreSi before)
  refine ⟨.succ first (.succ second (.zero _)),?_,loaded,(restored_ram before ds).1,
    (restored_ram before ds).2⟩
  change (restoreSi before).ip+3=35
  rw [middle];rfl

end SectorLisp.X86.FirmwareKeyboardRestoreSi
#print axioms SectorLisp.X86.FirmwareKeyboardRestoreSi.restored_ram
#print axioms SectorLisp.X86.FirmwareKeyboardRestoreSi.restore_si_actual
