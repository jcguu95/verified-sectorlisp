import SlispCompiler.Correctness.FullImageKeyboardQueueStackFrame
import SlispCompiler.Correctness.FullImageKeyboardQueueBodyCpuSteps
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 500000
/- Concrete body return and saved INT words, with explicit scratch bounds.
Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_queue_tail_memory_frame {st : State}
    (ds : st.segments .ds=fullImageKeyboardQueueSegment) {point : Address} (below : point.toNat<196864) :
    (fullImageKeyboardRestoreDs st).memory point=st.memory point := by
  exact fullImage_keyboard_queue_cursor_store_byte (st:=fullImageKeyboardAdvance st)
    ds ((fullImageKeyboardAdvance st).regs .di) point below

theorem fullImage_keyboard_queue_body_memory_frame {st : State}
    (loaded : FullImageKeyboardQueueCodeLoaded st) (cs : st.segments .cs=fullImageKeyboardQueueSegment)
    (ss : st.segments .ss=0x7c0) (entry : st.ip=0) (lower : 6≤(st.regs .sp).toNat)
    {point : Address} (below : point.toNat<196864)
    (outside : point.toNat<31744+((st.regs .sp).toNat-6) ∨ 31744+(st.regs .sp).toNat≤point.toNat) :
    (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)).memory point=st.memory point := by
  have pref := fullImage_keyboard_queue_prefix_cpu_steps loaded cs ss entry
  exact (fullImage_keyboard_queue_tail_memory_frame pref.2.2.1 below).trans
    (fullImage_keyboard_queue_prefix_memory_frame ss lower outside)

theorem fullImage_keyboard_queue_body_stack {st : State}
    (loaded : FullImageKeyboardQueueCodeLoaded st) (cs : st.segments .cs=fullImageKeyboardQueueSegment)
    (ss : st.segments .ss=0x7c0) (entry : st.ip=0) :
    (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)).regs .sp=st.regs .sp := by
  have pref := fullImage_keyboard_queue_prefix_cpu_steps loaded cs ss entry
  change (fullImageKeyboardPrivateDs st).regs .sp+2+2=st.regs .sp
  rw [pref.2.2.2.1]
  rw [BitVec.sub_add_cancel,BitVec.sub_add_cancel]

/-- The actual ten-body-instruction exit preserves the saved IP/CS and FLAGS
bytes. Stack scratch below the original entered SP is explicitly charged. -/
theorem fullImage_keyboard_queue_body_return_frame {st : State}
    (loaded : FullImageKeyboardQueueCodeLoaded st) (cs : st.segments .cs=fullImageKeyboardQueueSegment)
    (ss : st.segments .ss=0x7c0) (entry : st.ip=0)
    (lower : 6≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+5<32768) :
    BiosReturnFrame st (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)) ∧
    SavedWordBytes st (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)) 4 := by
  have bytes : ∀ distance : Nat,distance≤4 → SavedWordBytes st
      (fullImageKeyboardRestoreDs (fullImageKeyboardPrivateDs st)) distance := by
    intro distance small
    have address : (physical (st.segments .ss) (st.regs .sp+BitVec.ofNat 16 distance)).toNat=
        31744+(st.regs .sp).toNat+distance := by
      rw [ss,physical_boot_toNat]
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have next := address_next_toNat
      (show (physical (st.segments .ss) (st.regs .sp+BitVec.ofNat 16 distance)).toNat+1<1048576 by omega)
    constructor
    · exact fullImage_keyboard_queue_body_memory_frame loaded cs ss entry lower (by omega) (Or.inr (by omega))
    · exact fullImage_keyboard_queue_body_memory_frame loaded cs ss entry lower (by omega) (Or.inr (by omega))
  refine ⟨⟨fullImage_keyboard_queue_body_stack loaded cs ss entry,rfl,bytes 0 (by decide),bytes 2 (by decide)⟩,bytes 4 (by decide)⟩
end SlispCompiler.Correctness
