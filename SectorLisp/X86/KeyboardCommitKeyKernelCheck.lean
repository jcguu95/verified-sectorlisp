import SectorLisp.X86.KeyboardActualPrefixKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardCommitKey
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft
open FirmwareKeyboardSaveCursorDraft FirmwareKeyboardCodeWriteDraft

/-- Two actual handler stores commit the advanced cursor and the loaded key. -/
def saveCursor (before : State) : State :=
  execute (.mov (privateOperand 256) (.reg .si)) 4 before

def saveKey (before : State) : State :=
  execute (.mov (privateOperand 260) (.reg .ax)) 4 (saveCursor before)

theorem saved_memory (before : State) (ds : before.segments .ds=keyboardSegment) :
    (saveKey before).memory=
      write16 (write16 before.memory (physical keyboardSegment 256) (before.regs .si))
        (physical keyboardSegment 260) (before.regs .ax) := by
  change write16 (write16 before.memory (physical (before.segments .ds) 256) (before.regs .si))
    (physical (before.segments .ds) 260) (before.regs .ax)=_
  rw [ds]

/-- The stored words are read back from actual RAM, without a prescribed BIOS
key or an assumed completed firmware execution. -/
theorem saved_words (before : State) (ds : before.segments .ds=keyboardSegment) :
    read16 (saveKey before).memory (physical keyboardSegment 256)=before.regs .si ∧
    read16 (saveKey before).memory (physical keyboardSegment 260)=before.regs .ax := by
  rw [saved_memory before ds]
  constructor
  · rw [read16_frame (by decide) (by decide) (by decide) (by decide)]
    exact write16_at _ _ _
  · exact write16_at _ _ _

/-- The exact decoded IP20/IP24 instructions perform both stores, preserve
registers/segments/flags and retain the loaded handler for its remaining suffix.
This is a firmware progress step, not a keyboard-availability instance. -/
theorem commit_key_actual {before : State} (loaded : HandlerCodeLoaded before.memory)
    (cs : before.segments .cs=keyboardSegment) (ds : before.segments .ds=keyboardSegment)
    (entry : before.ip=20) :
    ArchitectureCore.Steps 2 before (saveKey before) ∧ (saveKey before).ip=28 ∧
    (saveKey before).regs=before.regs ∧ (saveKey before).segments=before.segments ∧
    (saveKey before).flags=before.flags ∧ HandlerCodeLoaded (saveKey before).memory ∧
    read16 (saveKey before).memory (physical keyboardSegment 256)=before.regs .si ∧
    read16 (saveKey before).memory (physical keyboardSegment 260)=before.regs .ax := by
  have firstDecode := handler_site_decode loaded cs .save_cursor entry
  have first : ArchitectureCore.Step before (saveCursor before) := by
    refine ⟨siteInstruction .save_cursor,4,firstDecode,?_⟩
    exact ArchitectureCore.Action.base false (.base (.base (.core
      (.mov (privateOperand 256) (.reg .si))))) 4 before
  have firstMemory : (saveCursor before).memory=
      write16 before.memory (physical keyboardSegment 256) (before.regs .si) := by
    change write16 before.memory (physical (before.segments .ds) 256) (before.regs .si)=_
    rw [ds]
  have firstCode : HandlerCodeLoaded (saveCursor before).memory := by
    rw [firstMemory]
    exact handler_loaded_private_write16 loaded _ _ (by decide)
  have firstIp : (saveCursor before).ip=24 := by
    change before.ip+4=24
    rw [entry]; rfl
  have secondDecode := handler_site_decode firstCode cs .save_key firstIp
  have second : ArchitectureCore.Step (saveCursor before) (saveKey before) := by
    refine ⟨siteInstruction .save_key,4,secondDecode,?_⟩
    exact ArchitectureCore.Action.base false (.base (.base (.core
      (.mov (privateOperand 260) (.reg .ax))))) 4 (saveCursor before)
  have code : HandlerCodeLoaded (saveKey before).memory := by
    rw [saved_memory before ds]
    exact handler_loaded_private_write16
      (handler_loaded_private_write16 loaded _ _ (by decide)) _ _ (by decide)
  refine ⟨.succ first (.succ second (.zero _)),?_,rfl,rfl,rfl,code,
    (saved_words before ds).1,(saved_words before ds).2⟩
  change (saveCursor before).ip+4=28
  rw [firstIp]; rfl

end SectorLisp.X86.FirmwareKeyboardCommitKey
#print axioms SectorLisp.X86.FirmwareKeyboardCommitKey.saved_memory
#print axioms SectorLisp.X86.FirmwareKeyboardCommitKey.saved_words
#print axioms SectorLisp.X86.FirmwareKeyboardCommitKey.commit_key_actual
