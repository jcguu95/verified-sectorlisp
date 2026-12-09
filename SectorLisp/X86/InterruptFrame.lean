import SectorLisp.X86.InterruptData
import SectorLisp.X86.GcFootprint

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure InterruptLayout (st : State) : Prop where
  ss : st.segments .ss = 0x7c0
  lower : 518 ≤ (st.regs .sp).toNat
  upper : (st.regs .sp).toNat+1 < 32768

private def interruptSlot (st : State) (distance : Nat) : Address :=
  physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 distance)

private theorem interrupt_slot_nat {st : State} (layout : InterruptLayout st)
    (distance : Nat) (bound : distance ≤ 6) :
    (interruptSlot st distance).toNat = 31744+((st.regs .sp).toNat-distance) := by
  unfold interruptSlot
  rw [layout.ss,physical_boot_toNat,
    word_decrement_toNat (st.regs .sp) distance (by have := layout.lower; omega)]

/-- The complete six-byte INT save interval is derived from its actual three
stores. Both lower symbols and upper caller bytes are protected. -/
theorem interrupt_byte_frame {st : State} (layout : InterruptLayout st)
    (vector : Byte) (length : Nat) (image : Word) {p : Address}
    (outside : p.toNat < 31744+((st.regs .sp).toNat-6) ∨
      31744+(st.regs .sp).toNat ≤ p.toNat) :
    (interruptData st vector length image).memory p = st.memory p := by
  have a2 := interrupt_slot_nat layout 2 (by decide)
  have a4 := interrupt_slot_nat layout 4 (by decide)
  have a6 := interrupt_slot_nat layout 6 (by decide)
  have lower := layout.lower
  have upper := layout.upper
  simp only [interruptSlot] at a2 a4 a6
  rw [interruptData_memory]
  rw [write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 6))
    (lower := 31744+((st.regs .sp).toNat-6)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [a6]; omega) (by rw [a6]; omega) (by rw [a6]; omega) outside]
  rw [write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 4))
    (lower := 31744+((st.regs .sp).toNat-6)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [a4]; omega) (by rw [a4]; omega) (by rw [a4]; omega) outside]
  rw [write16_interval_frame (address := physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 2))
    (lower := 31744+((st.regs .sp).toNat-6)) (upper := 31744+(st.regs .sp).toNat)
    (by rw [a2]; omega) (by rw [a2]; omega) (by rw [a2]; omega) outside]

private theorem interrupt_read_above {st : State} (layout : InterruptLayout st)
    (memory : Memory) (value : Word) (saved written : Nat)
    (savedBound : saved ≤ 6) (writtenBound : written ≤ 6) (apart : saved+2 ≤ written) :
    read16 (write16 memory
      (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 written)) value)
      (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 saved)) =
      read16 memory (physical (st.segments .ss) (st.regs .sp-BitVec.ofNat 16 saved)) := by
  have target := interrupt_slot_nat layout written writtenBound
  have point := interrupt_slot_nat layout saved savedBound
  have lower := layout.lower
  have upper := layout.upper
  have next : (interruptSlot st saved+1).toNat = (interruptSlot st saved).toNat+1 :=
    address_next_toNat (by rw [point]; omega)
  have first := word_interval_apart
    (address := interruptSlot st written) (p := interruptSlot st saved)
    (lower := (interruptSlot st written).toNat) (upper := (interruptSlot st written).toNat+2)
    (by rw [target]; omega) (Nat.le_refl _) (Nat.le_refl _) (Or.inr (by rw [target,point]; omega))
  have second := word_interval_apart
    (address := interruptSlot st written) (p := interruptSlot st saved+1)
    (lower := (interruptSlot st written).toNat) (upper := (interruptSlot st written).toNat+2)
    (by rw [target]; omega) (Nat.le_refl _) (Nat.le_refl _) (Or.inr (by rw [target,next,point]; omega))
  exact read16_frame first.1 first.2 second.1 second.2

theorem interrupt_stack_offsets {st : State} (layout : InterruptLayout st)
    (vector : Byte) (length : Nat) (image : Word) :
    (interruptData st vector length image).regs .sp+BitVec.ofNat 16 2 =
      st.regs .sp-BitVec.ofNat 16 4 ∧
    (interruptData st vector length image).regs .sp+BitVec.ofNat 16 4 =
      st.regs .sp-BitVec.ofNat 16 2 ∧
    (interruptData st vector length image).regs .sp+BitVec.ofNat 16 6 = st.regs .sp := by
  have lower := layout.lower
  have upper := layout.upper
  have bound := (st.regs .sp).isLt
  constructor
  · rw [interruptData_sp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  constructor
  · rw [interruptData_sp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · rw [interruptData_sp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega

/-- All three saved words come from the actual writes. Later stores are shown
disjoint from earlier saves; the caller's return position is not postulated. -/
theorem interrupt_saved_words {st : State} (layout : InterruptLayout st)
    (vector : Byte) (length : Nat) (image : Word) :
    loadWord (interruptData st vector length image) .ss
      ((interruptData st vector length image).regs .sp) = st.ip+BitVec.ofNat 16 length ∧
    loadWord (interruptData st vector length image) .ss
      ((interruptData st vector length image).regs .sp+BitVec.ofNat 16 2) = st.segments .cs ∧
    loadWord (interruptData st vector length image) .ss
      ((interruptData st vector length image).regs .sp+BitVec.ofNat 16 4) = image := by
  have offsets := interrupt_stack_offsets layout vector length image
  constructor
  · unfold loadWord
    rw [interruptData_ss,interruptData_sp,interruptData_memory]
    exact write16_at _ _ _
  constructor
  · unfold loadWord
    rw [interruptData_ss,offsets.1,interruptData_memory]
    rw [interrupt_read_above layout _ _ 4 6 (by decide) (by decide) (by decide)]
    exact write16_at _ _ _
  · unfold loadWord
    rw [interruptData_ss,offsets.2.1,interruptData_memory]
    rw [interrupt_read_above layout _ _ 2 6 (by decide) (by decide) (by decide),
      interrupt_read_above layout _ _ 2 4 (by decide) (by decide) (by decide)]
    exact write16_at _ _ _

/-- Without an intervening BIOS body, actual IRET reconstructs the saved
caller state. Memory retains the real six-byte INT save; it is not reset to an
assumed original heap or unchanged RAM. -/
theorem interrupt_iret_return {st : State} (layout : InterruptLayout st)
    (vector : Byte) (length : Nat) {image : Word} (validImage : FlagsImage st.flags image) :
    let out := iretData (interruptData st vector length image)
    out.ip = st.ip+BitVec.ofNat 16 length ∧ out.segments .cs = st.segments .cs ∧
    out.regs .sp = st.regs .sp ∧ out.flags = st.flags ∧
    (∀ reg, reg ≠ .sp → out.regs reg = st.regs reg) ∧
    (∀ segment, segment ≠ .cs → out.segments segment = st.segments segment) := by
  have saved := interrupt_saved_words layout vector length image
  have offsets := interrupt_stack_offsets layout vector length image
  have returned := iretData_return_words (interruptData st vector length image)
  refine ⟨returned.1.trans saved.1,returned.2.1.trans saved.2.1,
    returned.2.2.2.trans offsets.2.2,?_,?_,?_⟩
  · rw [returned.2.2.1,saved.2.2]
    exact validImage
  · intro reg apart
    change (if reg=.sp then _ else (if reg=.sp then _ else st.regs reg)) = _
    simp only [if_neg apart]
  · intro segment apart
    change (if segment=.cs then _ else (if segment=.cs then _ else st.segments segment)) = _
    simp only [if_neg apart]

end SectorLisp.X86

#print axioms SectorLisp.X86.interrupt_byte_frame
#print axioms SectorLisp.X86.interrupt_stack_offsets
#print axioms SectorLisp.X86.interrupt_saved_words
#print axioms SectorLisp.X86.interrupt_iret_return
