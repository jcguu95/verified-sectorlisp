import SlispCompiler.Correctness.FullImageKeyboardQueueCallAbi
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 1000000
/- Exact global keyboard footprint, including the independent INT10 stub.
Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_cursor_store_outside {st : State}
    (ds : st.segments .ds = fullImageKeyboardQueueSegment) (value : Word) (point : Address)
    (outside : point.toNat < 196864 ∨ 196866 ≤ point.toNat) :
    (storeWord st .ds 256 value).memory point = st.memory point := by
  have address : (physical (st.segments .ds) 256).toNat = 196864 := by
    rw [ds, fullImage_keyboard_private_address]; rfl
  change write16 st.memory (physical (st.segments .ds) 256) value point = st.memory point
  exact write16_interval_frame (lower := 196864) (upper := 196866)
    (by rw [address]; omega) (by rw [address]; omega) (by rw [address]; omega) outside

theorem fullImage_keyboard_queue_body_global_frame {st : State}
    (loaded : FullImageKeyboardQueueCodeLoaded st) (cs : st.segments .cs = fullImageKeyboardQueueSegment)
    (ss : st.segments .ss = 0x7c0) (entry : st.ip = 0) (lower : 6 ≤ (st.regs .sp).toNat)
    {point : Address} (cursorOutside : point.toNat < 196864 ∨ 196866 ≤ point.toNat)
    (stackOutside : point.toNat < 31744 + ((st.regs .sp).toNat - 6) ∨
      31744 + (st.regs .sp).toNat ≤ point.toNat) :
    (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)).memory point = st.memory point := by
  have pref := fullImage_keyboard_queue_prefix_cpu_steps loaded cs ss entry
  have tail : (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)).memory point =
      (fullImageKeyboardPrivateDs st).memory point := by
    exact fullImage_keyboard_cursor_store_outside (st := fullImageKeyboardAdvance (fullImageKeyboardPrivateDs st))
      pref.2.2.1 ((fullImageKeyboardAdvance (fullImageKeyboardPrivateDs st)).regs .di) point cursorOutside
  exact tail.trans (fullImage_keyboard_queue_prefix_memory_frame ss lower stackOutside)

theorem fullImage_keyboard_queue_call_global_frame {before : State} {image : Word}
    (loaded : FullImageKeyboardQueueCodeLoaded before) (vector : FullImageKeyboardQueueVectorLoaded before)
    (layout : InterruptLayout before) {point : Address}
    (cursorOutside : point.toNat < 196864 ∨ 196866 ≤ point.toNat)
    (stackOutside : point.toNat < 31744 + (before.regs .sp).toNat - 12 ∨
      31744 + (before.regs .sp).toNat ≤ point.toNat) :
    (fullImageKeyboardQueueReturned before image).memory point = before.memory point := by
  have target := fullImage_keyboard_queue_interrupt_target vector layout.ss image
  have code := fullImage_keyboard_queue_interrupt_code loaded layout.ss image
  have initialLower := layout.lower
  have sp : ((interruptData before 0x16 2 image).regs .sp).toNat = (before.regs .sp).toNat - 6 := by
    rw [interruptData_sp, word_decrement_toNat (before.regs .sp) 6 (by omega)]
  have body := fullImage_keyboard_queue_body_global_frame code target.1
    (by rw [interruptData_ss]; exact layout.ss) target.2 (by rw [sp]; omega) cursorOutside
    (by rw [sp]; rcases stackOutside with left | right; exact Or.inl (by omega); exact Or.inr (by omega))
  have original := interrupt_byte_frame layout (BitVec.ofNat 8 0x16) 2 image (p := point)
    (by rcases stackOutside with left | right; exact Or.inl (by omega); exact Or.inr (by omega))
  exact body.trans original

/-- The actual keyboard stores preserve all four INT10 vector bytes and its
high physical IRET byte. No teletype completion is assumed. -/
theorem fullImage_keyboard_queue_teletype_frame {before : State} {image : Word}
    (loaded : FullImageKeyboardQueueCodeLoaded before) (vector : FullImageKeyboardQueueVectorLoaded before)
    (layout : InterruptLayout before) (teletype : FullImageTeletypeStubLoaded before) :
    FullImageTeletypeStubLoaded (fullImageKeyboardQueueReturned before image) := by
  have lower := layout.lower
  have upper := layout.upper
  constructor
  · rw [fullImage_keyboard_queue_call_global_frame loaded vector layout (point := 64)
      (Or.inl (by decide)) (Or.inl (by change 64 < _; omega))]; exact teletype.vector0
  · rw [fullImage_keyboard_queue_call_global_frame loaded vector layout (point := 65)
      (Or.inl (by decide)) (Or.inl (by change 65 < _; omega))]; exact teletype.vector1
  · rw [fullImage_keyboard_queue_call_global_frame loaded vector layout (point := 66)
      (Or.inl (by decide)) (Or.inl (by change 66 < _; omega))]; exact teletype.vector2
  · rw [fullImage_keyboard_queue_call_global_frame loaded vector layout (point := 67)
      (Or.inl (by decide)) (Or.inl (by change 67 < _; omega))]; exact teletype.vector3
  · rw [fullImage_keyboard_queue_call_global_frame loaded vector layout (point := physical 0xf000 512)
      (Or.inr (by decide)) (Or.inr (by change _ ≤ 983552; omega))]; exact teletype.stub
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_cursor_store_outside
#print axioms SlispCompiler.Correctness.fullImage_keyboard_queue_body_global_frame
#print axioms SlispCompiler.Correctness.fullImage_keyboard_queue_call_global_frame
#print axioms SlispCompiler.Correctness.fullImage_keyboard_queue_teletype_frame
