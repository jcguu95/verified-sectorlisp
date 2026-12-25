import SlispCompiler.Correctness.FullImageKeyboardQueuePrefixCpuSteps
import SlispCompiler.Correctness.FullImageKeyboardScratchContract
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 300000
/- Actual scratch stores protect both sides of the charged six-byte body
window. Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_stack_slot_nat {st : State}
    (ss : st.segments .ss=0x7c0) (lower : 6≤(st.regs .sp).toNat)
    (distance : Nat) (bound : distance≤6) :
    (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 distance)).toNat=
      31744+((st.regs .sp).toNat-distance) := by
  rw [ss,physical_boot_toNat,word_decrement_toNat (st.regs .sp) distance (by omega)]

theorem fullImage_keyboard_queue_prefix_memory_frame {st : State}
    (ss : st.segments .ss=0x7c0) (lower : 6≤(st.regs .sp).toNat)
    {point : Address} (outside : point.toNat<31744+((st.regs .sp).toNat-6) ∨
      31744+(st.regs .sp).toNat≤point.toNat) :
    (fullImageKeyboardPrivateDs st).memory point=st.memory point := by
  have a2 := fullImage_keyboard_stack_slot_nat ss lower 2 (by decide)
  have a4 := fullImage_keyboard_stack_slot_nat ss lower 4 (by decide)
  have a6 := fullImage_keyboard_stack_slot_nat ss lower 6 (by decide)
  change (physical (st.segments .ss) (st.regs .sp-2)).toNat=31744+((st.regs .sp).toNat-2) at a2
  change (physical (st.segments .ss) (st.regs .sp-4)).toNat=31744+((st.regs .sp).toNat-4) at a4
  change (physical (st.segments .ss) (st.regs .sp-6)).toNat=31744+((st.regs .sp).toNat-6) at a6
  have upper := (st.regs .sp).isLt
  have sub4 : st.regs .sp-2-2=st.regs .sp-4 := by exact (BitVec.sub_sub _ _ _).trans (by rfl)
  have sub6 : st.regs .sp-2-2-2=st.regs .sp-6 := by rw [sub4];exact (BitVec.sub_sub _ _ _).trans (by rfl)
  change write16 (write16 (write16 st.memory
    (physical (st.segments .ss) (st.regs .sp-2)) (st.segments .ds))
    (physical (st.segments .ss) (st.regs .sp-2-2)) (st.regs .di))
    (physical (st.segments .ss) (st.regs .sp-2-2-2)) (st.segments .cs) point=st.memory point
  rw [sub6,sub4]
  rw [write16_interval_frame (address:=physical (st.segments .ss) (st.regs .sp-6))
    (lower:=31744+((st.regs .sp).toNat-6)) (upper:=31744+(st.regs .sp).toNat)
    (by rw [a6];omega) (by rw [a6];omega) (by rw [a6];omega) outside]
  rw [write16_interval_frame (address:=physical (st.segments .ss) (st.regs .sp-4))
    (lower:=31744+((st.regs .sp).toNat-6)) (upper:=31744+(st.regs .sp).toNat)
    (by rw [a4];omega) (by rw [a4];omega) (by rw [a4];omega) outside]
  exact write16_interval_frame (address:=physical (st.segments .ss) (st.regs .sp-2))
    (lower:=31744+((st.regs .sp).toNat-6)) (upper:=31744+(st.regs .sp).toNat)
    (by rw [a2];omega) (by rw [a2];omega) (by rw [a2];omega) outside

/-- The actual INT plus four-body-instruction prefix satisfies the enlarged
boot frame. No original Lisp heap/caller byte outside it is changed. -/
theorem fullImage_keyboard_queue_interrupt_prefix_frame {before : State}
    (layout : InterruptLayout before) (image : Word) {point : Address}
    (safe : FullImageKeyboardBootProtected before 6 point) :
    (fullImageKeyboardPrivateDs (interruptData before 0x16 2 image)).memory point=before.memory point := by
  have lower := layout.lower
  have enteredSp : ((interruptData before 0x16 2 image).regs .sp).toNat=(before.regs .sp).toNat-6 := by
    rw [interruptData_sp,word_decrement_toNat (before.regs .sp) 6 (by omega)]
  have body := fullImage_keyboard_queue_prefix_memory_frame (st:=interruptData before 0x16 2 image)
    (by rw [interruptData_ss];exact layout.ss) (by rw [enteredSp];omega)
    (point:=point) (by rw [enteredSp];rcases safe.2.2 with below | above;exact Or.inl (by omega);exact Or.inr (by omega))
  have saved := interrupt_byte_frame layout (BitVec.ofNat 8 0x16) 2 image (p:=point)
    (by rcases safe.2.2 with below | above;exact Or.inl (by omega);exact Or.inr (by omega))
  exact body.trans saved
end SlispCompiler.Correctness
