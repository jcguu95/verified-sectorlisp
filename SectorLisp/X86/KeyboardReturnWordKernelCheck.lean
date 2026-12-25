import SectorLisp.X86.KeyboardRestoreSiKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardReturnWord
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardSaveCursorDraft
open FirmwareKeyboardCodeWriteDraft

def pushReturn (before : State) : State := execute (.push (.reg .ax)) 1 before

def restoreKey (before : State) : State :=
  execute (.mov (.reg .ax) (privateOperand 260)) 4 (pushReturn before)

/-- The exact handler PUSH saves its actual AX to the boot stack. -/
theorem return_memory (before : State) (ss : before.segments .ss=0x7c0) :
    (restoreKey before).memory=write16 before.memory
      (physical 0x7c0 (before.regs .sp-2)) (before.regs .ax) := by
  change write16 before.memory (physical (before.segments .ss) (before.regs .sp-2))
    (before.regs .ax)=_
  rw [ss]

/-- The pushed return word is actual RAM, and AX is restored from actual
private key RAM. No desired service key or completed handler is assumed. -/
theorem return_words (before : State) (ss : before.segments .ss=0x7c0)
    (ds : before.segments .ds=keyboardSegment) :
    read16 (restoreKey before).memory (physical 0x7c0 (before.regs .sp-2))=before.regs .ax ∧
    (restoreKey before).regs .ax=read16 (restoreKey before).memory (physical keyboardSegment 260) ∧
    (restoreKey before).regs .sp=before.regs .sp-2 := by
  refine ⟨?_,?_,rfl⟩
  · rw [return_memory before ss];exact write16_at _ _ _
  · change read16 (pushReturn before).memory (physical (before.segments .ds) 260)=_
    rw [ds];rfl

/-- Exact decoded IP35/IP36 progress preserves the loaded firmware and
actual pushed return word, with only the concrete stack segment/range duties. -/
theorem push_restore_actual {before : State} (loaded : HandlerCodeLoaded before.memory)
    (cs : before.segments .cs=keyboardSegment) (ds : before.segments .ds=keyboardSegment)
    (ss : before.segments .ss=0x7c0) (entry : before.ip=35)
    (stack : 2≤(before.regs .sp).toNat) :
    ArchitectureCore.Steps 2 before (restoreKey before) ∧ (restoreKey before).ip=40 ∧
    HandlerCodeLoaded (restoreKey before).memory ∧
    read16 (restoreKey before).memory (physical 0x7c0 (before.regs .sp-2))=before.regs .ax ∧
    (restoreKey before).regs .ax=read16 (restoreKey before).memory (physical keyboardSegment 260) ∧
    (restoreKey before).regs .sp=before.regs .sp-2 ∧
    (restoreKey before).segments=before.segments ∧ (restoreKey before).flags=before.flags := by
  have first : ArchitectureCore.Step before (pushReturn before) := by
    refine ⟨siteInstruction .push_return_ip,1,handler_site_decode loaded cs .push_return_ip entry,?_⟩
    exact ArchitectureCore.Action.base false (.base (.base (.core (.push (.reg .ax))))) 1 before
  have noWrap : (before.regs .sp-2).toNat+1<65536 := by
    change (before.regs .sp-BitVec.ofNat 16 2).toNat+1<65536
    have sub:=word_decrement_toNat (before.regs .sp) 2 stack
    rw [sub];have upper:=(before.regs .sp).isLt;omega
  have middleCode : HandlerCodeLoaded (pushReturn before).memory := by
    change HandlerCodeLoaded (write16 before.memory
      (physical (before.segments .ss) (before.regs .sp-2)) (before.regs .ax))
    rw [ss];exact handler_loaded_boot_write16 loaded _ _ noWrap
  have middleCs : (pushReturn before).segments .cs=keyboardSegment := cs
  have middleIp : (pushReturn before).ip=36 := by
    change before.ip+1=36;rw [entry];rfl
  have second : ArchitectureCore.Step (pushReturn before) (restoreKey before) := by
    refine ⟨siteInstruction .restore_key,4,handler_site_decode middleCode middleCs .restore_key middleIp,?_⟩
    exact ArchitectureCore.Action.base false (.base (.base (.core
      (.mov (.reg .ax) (privateOperand 260))))) 4 (pushReturn before)
  refine ⟨.succ first (.succ second (.zero _)),?_,middleCode,
    (return_words before ss ds).1,(return_words before ss ds).2.1,
    (return_words before ss ds).2.2,rfl,rfl⟩
  change (pushReturn before).ip+4=40;rw [middleIp];rfl

end SectorLisp.X86.FirmwareKeyboardReturnWord
#print axioms SectorLisp.X86.FirmwareKeyboardReturnWord.return_memory
#print axioms SectorLisp.X86.FirmwareKeyboardReturnWord.return_words
#print axioms SectorLisp.X86.FirmwareKeyboardReturnWord.push_restore_actual
