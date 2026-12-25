import SlispCompiler.Correctness.FullImageKeyboardQueueBodyCpuSteps
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 300000
/- Actual device cursor store. Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_queue_tail_cursor {st : State} {cursor : Word}
    (ds : st.segments .ds=fullImageKeyboardQueueSegment)
    (cursorWord : read16 st.memory (physical fullImageKeyboardQueueSegment 256)=cursor) :
    read16 (fullImageKeyboardRestoreDs st).memory (physical fullImageKeyboardQueueSegment 256)=cursor+st.regs .bx := by
  have di : (fullImageKeyboardCursor st).regs .di=cursor := by
    change read16 st.memory (physical (st.segments .ds) 256)=cursor
    rw [ds,cursorWord]
  change read16 (write16 st.memory (physical (st.segments .ds) 256)
      ((fullImageKeyboardAdvance st).regs .di)) (physical fullImageKeyboardQueueSegment 256)=cursor+st.regs .bx
  rw [ds,write16_at]
  change (fullImageKeyboardCursor st).regs .di+st.regs .bx=cursor+st.regs .bx
  rw [di]

theorem fullImage_keyboard_queue_body_cursor {st : State} {cursor : Word}
    (loaded : FullImageKeyboardQueueCodeLoaded st) (cs : st.segments .cs=fullImageKeyboardQueueSegment)
    (ss : st.segments .ss=0x7c0) (entry : st.ip=0)
    (cursorWord : read16 st.memory (physical fullImageKeyboardQueueSegment 256)=cursor) :
    read16 (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)).memory
      (physical fullImageKeyboardQueueSegment 256)=cursor+st.regs .bx := by
  have pref := fullImage_keyboard_queue_prefix_cpu_steps loaded cs ss entry
  have cursorOut := fullImage_keyboard_queue_tail_cursor pref.2.2.1 ((pref.2.2.2.2.2.2 256).trans cursorWord)
  rw [pref.2.2.2.2.1 .bx (by decide)] at cursorOut
  exact cursorOut
end SlispCompiler.Correctness
