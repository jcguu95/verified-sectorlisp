import SlispCompiler.Correctness.FullImageKeyboardQueueReturnFrame
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86
set_option maxHeartbeats 500000
/- Actual saved DS/DI words survive deeper scratch stores. Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_stack_read_above {st : State}
    (ss : st.segments .ss=0x7c0) (lower : 6≤(st.regs .sp).toNat)
    (memory : Memory) (value : Word) (saved written : Nat)
    (savedBound : saved≤6) (writtenBound : written≤6) (apart : saved+2≤written) :
    read16 (write16 memory (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 written)) value)
      (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 saved))=
      read16 memory (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 saved)) := by
  have target := fullImage_keyboard_stack_slot_nat ss lower written writtenBound
  have point := fullImage_keyboard_stack_slot_nat ss lower saved savedBound
  have upper := (st.regs .sp).isLt
  have next := address_next_toNat
    (show (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 saved)).toNat+1<1048576 by omega)
  unfold read16
  rw [write16_interval_frame (address:=physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 written))
    (lower:=(physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 written)).toNat)
    (upper:=(physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 written)).toNat+2)
    (by omega) (Nat.le_refl _) (Nat.le_refl _) (Or.inr (by omega)),
    write16_interval_frame (address:=physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 written))
    (lower:=(physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 written)).toNat)
    (upper:=(physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 written)).toNat+2)
    (by omega) (Nat.le_refl _) (Nat.le_refl _) (Or.inr (by omega))]

theorem fullImage_keyboard_queue_prefix_saved_registers {st : State}
    (ss : st.segments .ss=0x7c0) (lower : 6≤(st.regs .sp).toNat) :
    read16 (fullImageKeyboardPrivateDs st).memory (physical (st.segments .ss) (st.regs .sp-4))=st.regs .di ∧
    read16 (fullImageKeyboardPrivateDs st).memory (physical (st.segments .ss) (st.regs .sp-2))=st.segments .ds := by
  have sub4 : st.regs .sp-2-2=st.regs .sp-4 := (BitVec.sub_sub _ _ _).trans (by rfl)
  have sub6 : st.regs .sp-2-2-2=st.regs .sp-6 := by rw [sub4];exact (BitVec.sub_sub _ _ _).trans (by rfl)
  have memory : (fullImageKeyboardPrivateDs st).memory=
      write16 (write16 (write16 st.memory (physical (st.segments .ss) (st.regs .sp-2)) (st.segments .ds))
        (physical (st.segments .ss) (st.regs .sp-4)) (st.regs .di))
        (physical (st.segments .ss) (st.regs .sp-6)) (st.segments .cs) := by
    change write16 (write16 (write16 st.memory (physical (st.segments .ss) (st.regs .sp-2)) (st.segments .ds))
      (physical (st.segments .ss) (st.regs .sp-2-2)) (st.regs .di))
      (physical (st.segments .ss) (st.regs .sp-2-2-2)) (st.segments .cs)=_
    rw [sub6,sub4]
  rw [memory]
  constructor
  · have frame := fullImage_keyboard_stack_read_above ss lower
      (write16 (write16 st.memory (physical (st.segments .ss) (st.regs .sp-2)) (st.segments .ds))
        (physical (st.segments .ss) (st.regs .sp-4)) (st.regs .di)) (st.segments .cs) 4 6 (by decide) (by decide) (by decide)
    exact frame.trans (write16_at _ _ _)
  · have frame6 := fullImage_keyboard_stack_read_above ss lower
      (write16 (write16 st.memory (physical (st.segments .ss) (st.regs .sp-2)) (st.segments .ds))
        (physical (st.segments .ss) (st.regs .sp-4)) (st.regs .di)) (st.segments .cs) 2 6 (by decide) (by decide) (by decide)
    have frame4 := fullImage_keyboard_stack_read_above ss lower
      (write16 st.memory (physical (st.segments .ss) (st.regs .sp-2)) (st.segments .ds))
      (st.regs .di) 2 4 (by decide) (by decide) (by decide)
    exact frame6.trans (frame4.trans (write16_at _ _ _))
end SlispCompiler.Correctness
