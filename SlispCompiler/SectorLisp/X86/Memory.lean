import SectorLisp.X86.State

namespace SectorLisp.X86

/-- Consecutive byte addresses remain distinct even at physical bus wrap. -/
theorem address_next_ne (a : Address) : a ≠ a + 1 := by
  intro same
  have equality := congrArg BitVec.toNat same
  have bound : a.toNat < 1048576 := a.isLt
  simp at equality
  omega

theorem write16_at (m : Memory) (a : Address) (v : Word) :
    read16 (write16 m a v) a = v := by
  have different := address_next_ne a
  apply BitVec.eq_of_toNat_eq
  have bound : v.toNat < 65536 := v.isLt
  simp [read16, write16, storeByte, different]
  omega

theorem write16_frame {m : Memory} {a p : Address} {v : Word}
    (first : p ≠ a) (second : p ≠ a + 1) : (write16 m a v) p = m p := by
  simp only [write16, storeByte, if_neg second, if_neg first]

theorem read16_frame {m : Memory} {a p : Address} {v : Word}
    (first : p ≠ a) (second : p ≠ a + 1)
    (third : p + 1 ≠ a) (fourth : p + 1 ≠ a + 1) :
    read16 (write16 m a v) p = read16 m p := by
  unfold read16
  rw [write16_frame first second, write16_frame third fourth]

/-- For the fixed boot segment, all 16-bit offsets are below physical bus wrap. -/
theorem physical_boot_toNat (offset : Word) :
    (physical 0x07c0 offset).toNat = 31744 + offset.toNat := by
  have bound : offset.toNat < 65536 := offset.isLt
  simp [physical]
  omega

theorem physical_boot_injective {a b : Word} (same : physical 0x07c0 a = physical 0x07c0 b) :
    a = b := by
  apply BitVec.eq_of_toNat_eq
  have equality := congrArg BitVec.toNat same
  rw [physical_boot_toNat, physical_boot_toNat] at equality
  omega

end SectorLisp.X86

#print axioms SectorLisp.X86.address_next_ne
#print axioms SectorLisp.X86.write16_at
#print axioms SectorLisp.X86.write16_frame
#print axioms SectorLisp.X86.read16_frame
#print axioms SectorLisp.X86.physical_boot_toNat
#print axioms SectorLisp.X86.physical_boot_injective
