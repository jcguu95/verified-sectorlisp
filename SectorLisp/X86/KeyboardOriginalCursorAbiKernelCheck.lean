import SectorLisp.X86.KeyboardBodyCursorKernelCheck
import SectorLisp.X86.KeyboardSavedBytesKernelCheck
import SectorLisp.X86.KeyboardInterruptInputRamKernelCheck

namespace SectorLisp.X86.FirmwareKeyboardOriginalCursorAbi
open FirmwareKeyboardProgramDraft FirmwareKeyboardFetchDraft FirmwareKeyboardBodyCursor
open FirmwareKeyboardProtectedMemory
open FirmwareKeyboardPhase FirmwareKeyboardBootFrame FirmwareKeyboardSiteFrame
open FirmwareKeyboardInterruptEntryDraft FirmwareKeyboardSavedBytes
open ContextualFirmwareDesignDraft FirmwareBoundaryDraft

/-- The actual original INT produces a25-step first body satisfying the
independent keyboard ABI. Queue/key service and environment transport are
separate obligations; the body and saved RAM are constructed here. -/
theorem original_cursor_abi_exists {before : State} (layout : InterruptLayout before)
    (vector : FirmwareKeyboardVectorDraft.KeyboardVectorCompatible before.memory)
    (loaded : HandlerCodeLoaded before.memory) (cs : before.segments .cs=0x7c0)
    (ds : before.segments .ds=0x7c0) (entry : before.ip=98)
    (forward : before.flags.direction=false) (image : Word) (valid : FlagsImage before.flags image) :
    ∃ exited, FirstIretFirmwareBody 25 (interruptData before (BitVec.ofNat 8 22) 2 image) exited ∧
      KeyboardFirmwareFrame before exited image ∧
      exited.regs .ax=read16 exited.memory (physical keyboardSegment 260) ∧
      exited.regs .ax=read16 before.memory (physical inputSegment
        (read16 before.memory (physical keyboardSegment 256))) ∧
      (∀ point,SafePoint point → exited.memory point=before.memory point) ∧
      read16 exited.memory (physical keyboardSegment 256)=read16 before.memory (physical keyboardSegment 256)+2 := by
  let entered:=interruptData before (BitVec.ofNat 8 22) 2 image
  have initial:=keyboard_interrupt_loaded_first_decode layout vector loaded image
  have enteredSs : entered.segments .ss=0x7c0 := layout.ss
  have enteredDf : entered.flags.direction=false := forward
  have enteredNat : (entered.regs .sp).toNat=(before.regs .sp).toNat-6 := by
    change (before.regs .sp-BitVec.ofNat 16 6).toNat=_
    exact word_decrement_toNat _ 6 (by have lower:=layout.lower;omega)
  have stack : (entered.regs .sp).toNat+5<65536 := by
    rw [enteredNat];have upper:=layout.upper;have lower:=layout.lower;omega
  obtain ⟨exited,run,ip,code,decoded,sp,ss',frame,si,ram,returnIp,restoredDs,key,keyOrigin,memoryFrame,cursorFrame⟩:=
    body_return_cursor_exists initial.1 initial.2.1 enteredSs initial.2.2.1 enteredDf stack
  have saved:=interrupt_saved_words layout (BitVec.ofNat 8 22) 2 image
  have savedIp : read16 entered.memory (physical 0x7c0 (entered.regs .sp))=100 := by
    have same:=saved.1
    change read16 entered.memory (physical (entered.segments .ss) (entered.regs .sp))=_ at same
    rw [enteredSs,entry] at same
    exact same
  have savedCs : read16 entered.memory (physical 0x7c0 (entered.regs .sp+2))=before.segments .cs := by
    have same:=saved.2.1
    change read16 entered.memory (physical (entered.segments .ss) (entered.regs .sp+2))=_ at same
    rw [enteredSs] at same;exact same
  have savedFlags : read16 entered.memory (physical 0x7c0 (entered.regs .sp+4))=image := by
    have same:=saved.2.2
    change read16 entered.memory (physical (entered.segments .ss) (entered.regs .sp+4))=_ at same
    rw [enteredSs] at same;exact same
  have exitFlags : flagsOfWord (loadWord exited .ss (exited.regs .sp+4))=before.flags := by
    change flagsOfWord (read16 exited.memory (physical (exited.segments .ss) (exited.regs .sp+4)))=_
    rw [ss',enteredSs,sp]
    have same:=saved_word ram 4 (by decide) (by decide) stack
    exact (congrArg flagsOfWord same).trans ((congrArg flagsOfWord savedFlags).trans valid)
  have abi : KeyboardFirmwareFrame before exited image := by
    refine ⟨⟨sp,ss',?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
    · have bytes:=word_bytes _ (returnIp.trans savedIp.symm)
      change SavedWordBytes entered exited 0
      unfold SavedWordBytes
      simp only [BitVec.add_zero]
      rw [enteredSs]
      exact bytes
    · change exited.memory (physical (entered.segments .ss) (entered.regs .sp+2))=_ ∧
        exited.memory (physical (entered.segments .ss) (entered.regs .sp+2)+1)=_
      rw [enteredSs]
      exact word_bytes _ (saved_word ram 2 (by decide) (by decide) stack)
    · intro reg ax notSp
      by_cases isSi : reg=.si
      · subst reg;exact si
      · exact frame.1 reg ax isSi notSp
    · intro segment notCs
      cases segment with
      | cs => exact False.elim (notCs rfl)
      | es => exact frame.2.1 .es (by decide)
      | ss => exact frame.2.1 .ss (by decide)
      | ds => exact restoredDs.trans (savedCs.trans (cs.trans ds.symm))
    · exact congrArg Flags.direction exitFlags
    · exact congrArg Flags.interrupt exitFlags
    · exact congrArg Flags.trap exitFlags
    · intro point outsideBoot
      have target : (physical 0x7c0 (entered.regs .sp)).toNat=31744+((before.regs .sp).toNat-6) := by
        rw [physical_boot_toNat,enteredNat]
      have targetNext : (physical 0x7c0 (entered.regs .sp)+1).toNat=31744+((before.regs .sp).toNat-6)+1 := by
        change ((physical 0x7c0 (entered.regs .sp)).toNat+1)%1048576=_
        rw [target];have upper:=layout.upper;exact Nat.mod_eq_of_lt (by omega)
      apply ram point (by have upper:=outsideBoot.2.1;omega)
      · intro equal
        have same:=congrArg BitVec.toNat equal;rw [target] at same
        have outside:=outsideBoot.2.2;have lower:=layout.lower;omega
      · intro equal
        have same:=congrArg BitVec.toNat equal;rw [targetNext] at same
        have outside:=outsideBoot.2.2;have lower:=layout.lower;omega
  have originalKey : exited.regs .ax=read16 before.memory (physical inputSegment
      (read16 before.memory (physical keyboardSegment 256))) := by
    have cursor:=FirmwareKeyboardInterruptInputRam.interrupt_cursor layout.ss image
    have input:=FirmwareKeyboardInterruptInputRam.interrupt_input layout.ss image
      (read16 before.memory (physical keyboardSegment 256))
    exact keyOrigin.trans ((congrArg (fun cursor=>read16 entered.memory (physical inputSegment cursor)) cursor).trans input)
  refine ⟨exited,run.first_body ⟨ss',sp,decoded⟩,abi,key,originalKey,?_,?_⟩
  ·
    intro point safe
    have interruptMemory : entered.memory point=before.memory point := by
      apply interrupt_byte_frame layout (BitVec.ofNat 8 22) 2 image
      rcases safe with low | high
      · exact Or.inl (by omega)
      · have upper:=layout.upper;exact Or.inr (by omega)
    exact (memoryFrame point safe).trans interruptMemory
  · exact cursorFrame.trans (congrArg (fun x : Word=>x+2)
      (FirmwareKeyboardInterruptInputRam.interrupt_cursor layout.ss image))

end SectorLisp.X86.FirmwareKeyboardOriginalCursorAbi
#print axioms SectorLisp.X86.FirmwareKeyboardOriginalCursorAbi.original_cursor_abi_exists
