import SlispCompiler.Correctness.FullImageKeyboardQueueSavedRegisters
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 500000
/- Restore actual saved DS/DI, not assumed ABI endpoints. Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_queue_tail_stack_word {st : State}
    (ds : st.segments .ds=fullImageKeyboardQueueSegment) (ss : st.segments .ss=0x7c0) (offset : Word) :
    read16 (fullImageKeyboardRestoreDs st).memory (physical (st.segments .ss) offset)=
      read16 st.memory (physical (st.segments .ss) offset) := by
  have address : (physical (st.segments .ss) offset).toNat=31744+offset.toNat := by rw [ss,physical_boot_toNat]
  have bound := offset.isLt
  have next := address_next_toNat (show (physical (st.segments .ss) offset).toNat+1<1048576 by omega)
  unfold read16
  rw [fullImage_keyboard_queue_tail_memory_frame ds (by omega),fullImage_keyboard_queue_tail_memory_frame ds (by omega)]

theorem fullImage_keyboard_queue_tail_restored_words {st : State}
    (ds : st.segments .ds=fullImageKeyboardQueueSegment) (ss : st.segments .ss=0x7c0) :
    (fullImageKeyboardRestoreDs st).regs .di=loadWord st .ss (st.regs .sp) ∧
    (fullImageKeyboardRestoreDs st).segments .ds=loadWord st .ss (st.regs .sp+2) := by
  constructor
  · change read16 (fullImageKeyboardRestoreDs st).memory (physical (st.segments .ss) (st.regs .sp))=_
    exact fullImage_keyboard_queue_tail_stack_word ds ss _
  · change read16 (fullImageKeyboardRestoreDs st).memory (physical (st.segments .ss) (st.regs .sp+2))=_
    exact fullImage_keyboard_queue_tail_stack_word ds ss _

theorem fullImage_keyboard_queue_tail_register_frame {st : State} :
    (∀ reg,reg≠.ax → reg≠.di → reg≠.sp → (fullImageKeyboardRestoreDs st).regs reg=st.regs reg) ∧
    (∀ segment,segment≠.ds → (fullImageKeyboardRestoreDs st).segments segment=st.segments segment) := by
  constructor
  · intro reg notAx notDi notSp
    simp [fullImageKeyboardRestoreDs,fullImageKeyboardRestoreDi,fullImageKeyboardSaveCursor,fullImageKeyboardAdvance,
      fullImageKeyboardKey,fullImageKeyboardCursor,RuntimeCore.execute,RuntimeCore.popSegmentData,
      execute,setReg,setIp,setMemory,storeWord,readOperand,writeOperand,setFlags,notAx,notDi,notSp]
  · intro segment notDs
    change (if segment=.ds then _ else st.segments segment)=st.segments segment
    exact if_neg notDs


/-- Every original non-AX register and every segment is recovered by the ten
actual body instructions, with the real saved words and scratch lower bound. -/
theorem fullImage_keyboard_queue_body_register_abi {st : State}
    (loaded : FullImageKeyboardQueueCodeLoaded st) (cs : st.segments .cs=fullImageKeyboardQueueSegment)
    (ss : st.segments .ss=0x7c0) (entry : st.ip=0) (lower : 6≤(st.regs .sp).toNat) :
    (∀ reg,reg≠.ax → (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)).regs reg=st.regs reg) ∧
    (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)).segments=st.segments := by
  have pref := fullImage_keyboard_queue_prefix_cpu_steps loaded cs ss entry
  have words := fullImage_keyboard_queue_prefix_saved_registers ss lower
  have tail := fullImage_keyboard_queue_tail_restored_words pref.2.2.1 ss
  have di : (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)).regs .di=st.regs .di := by
    rw [tail.1]
    unfold loadWord
    change read16 (fullImageKeyboardPrivateDs st).memory (physical (st.segments .ss) ((fullImageKeyboardPrivateDs st).regs .sp))=_
    rw [pref.2.2.2.1]
    have offset : st.regs .sp-2-2=st.regs .sp-4 := (BitVec.sub_sub _ _ _).trans (by rfl)
    rw [offset];exact words.1
  have ds : (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)).segments .ds=st.segments .ds := by
    rw [tail.2]
    unfold loadWord
    change read16 (fullImageKeyboardPrivateDs st).memory (physical (st.segments .ss) ((fullImageKeyboardPrivateDs st).regs .sp+2))=_
    rw [pref.2.2.2.1,BitVec.sub_add_cancel];exact words.2
  constructor
  · intro reg notAx
    by_cases isSp : reg=.sp
    · subst reg;exact fullImage_keyboard_queue_body_stack loaded cs ss entry
    by_cases isDi : reg=.di
    · subst reg;exact di
    exact ((fullImage_keyboard_queue_tail_register_frame (st:=fullImageKeyboardPrivateDs st)).1 reg notAx isDi isSp).trans (pref.2.2.2.2.1 reg isSp)
  · funext segment
    by_cases isDs : segment=.ds
    · subst segment;exact ds
    have saved := (fullImage_keyboard_queue_tail_register_frame (st:=fullImageKeyboardPrivateDs st)).2 segment isDs
    rw [saved]
    cases segment <;> simp_all [fullImageKeyboardPrivateDs,fullImageKeyboardPushCs,fullImageKeyboardSaveDi,fullImageKeyboardSaveDs,
      RuntimeCore.execute,RuntimeCore.pushSegmentData,RuntimeCore.popSegmentData,execute,setReg,setIp,setMemory,storeWord]
end SlispCompiler.Correctness
