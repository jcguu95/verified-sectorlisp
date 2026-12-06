import SectorLisp.X86.RuntimeCode

namespace SectorLisp.X86

/-- The fixed NIL symbol header is also the word loaded by the assembly's
unconditional Car(arguments) read when the argument pointer is zero. This
memory fact does not assert a complete PRINT execution or any BIOS behavior. -/
theorem runtime_nil_car_word {st : State} (loaded : RuntimeCodeLoaded st)
    (cs : st.segments .cs = 0x7c0) (ds : st.segments .ds = 0x7c0) :
    loadWord st .ds (BitVec.ofNat 16 0) = BitVec.ofNat 16 18766 := by
  have low : (st.memory (physical 0x7c0 (BitVec.ofNat 16 0))).toNat = 78 := by
    have byte := loaded 0 (by decide)
    rw [cs,show binaryByte 0=78 from by decide] at byte
    exact byte
  have high : (st.memory (physical 0x7c0 (BitVec.ofNat 16 1))).toNat = 73 := by
    have byte := loaded 1 (by decide)
    rw [cs,show binaryByte 1=73 from by decide] at byte
    exact byte
  have next : physical 0x7c0 (BitVec.ofNat 16 0)+1 =
      physical 0x7c0 (BitVec.ofNat 16 1) := by decide
  unfold loadWord read16
  rw [ds,next,low,high]
  rfl

/-- Under boot DS, that pointer's subsequent byte read is physical 0xc54e. -/
theorem empty_print_boot_address :
    physical 0x7c0 (BitVec.ofNat 16 18766) = BitVec.ofNat 20 50510 := by decide

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_nil_car_word
#print axioms SectorLisp.X86.empty_print_boot_address
