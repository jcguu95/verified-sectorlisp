import SectorLisp.X86.GcStack

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- A two-byte architectural store lies in the half-open physical interval
[lower,upper). Either side of that interval is protected, including symbols
below a stack floor and caller words above a stack ceiling. -/
theorem word_interval_apart {address p : Address} {lower upper : Nat}
    (busBound : address.toNat + 1 < 1048576)
    (floor : lower ≤ address.toNat) (ceiling : address.toNat + 2 ≤ upper)
    (outside : p.toNat < lower ∨ upper ≤ p.toNat) :
    p ≠ address ∧ p ≠ address + 1 := by
  have next : (address + 1).toNat = address.toNat + 1 := address_next_toNat busBound
  constructor
  · intro eq
    have number := congrArg BitVec.toNat eq
    rcases outside with below | above <;> omega
  · intro eq
    have number := congrArg BitVec.toNat eq
    rw [next] at number
    rcases outside with below | above <;> omega

theorem write16_interval_frame {memory : Memory} {address p : Address} {value : Word}
    {lower upper : Nat} (busBound : address.toNat + 1 < 1048576)
    (floor : lower ≤ address.toNat) (ceiling : address.toNat + 2 ≤ upper)
    (outside : p.toNat < lower ∨ upper ≤ p.toNat) :
    write16 memory address value p = memory p := by
  have apart := word_interval_apart busBound floor ceiling outside
  exact write16_frame apart.1 apart.2

/-- Offset bounds establish the physical interval of an actual SS word store.
The caller supplies a stack floor/ceiling, not an unchanged-memory premise. -/
theorem stack_store_interval_frame {st : State} {offset : Word}
    (layout : StackWordLayout st offset) (value : Word) {floor ceiling : Nat}
    (lower : floor ≤ offset.toNat) (upper : offset.toNat + 2 ≤ ceiling)
    {p : Address} (outside : p.toNat < 31744 + floor ∨ 31744 + ceiling ≤ p.toNat) :
    (storeWord st .ss offset value).memory p = st.memory p := by
  change write16 st.memory (physical (st.segments .ss) offset) value p = _
  apply write16_interval_frame (lower := 31744+floor) (upper := 31744+ceiling) (stack_word_bounds layout).2
  · rw [layout.ss, physical_boot_toNat]
    omega
  · rw [layout.ss, physical_boot_toNat]
    omega
  · exact outside

/-- Bytes strictly below a bounded SS store survive both little-endian writes. -/
theorem stack_store_lower_byte {st : State} {offset : Word}
    (layout : StackWordLayout st offset) (value : Word) {p : Address}
    (below : p.toNat < 31744 + offset.toNat) :
    (storeWord st .ss offset value).memory p = st.memory p :=
  stack_store_interval_frame layout value (Nat.le_refl _) (Nat.le_refl _) (Or.inl below)

/-- Cons's exact four-byte heap footprint. This covers both sides, rather than
only the fixed code prefix or particular old heap fields. -/
theorem cons_interval_frame {st : State} (layout : ConsLayout st) {p : Address}
    (outside : p.toNat < 31744 + (st.regs .cx).toNat ∨
      31744 + (st.regs .cx).toNat + 4 ≤ p.toNat) :
    (cons6 st).memory p = st.memory p := by
  have first : (consFirst st).toNat = 31744 + (st.regs .cx).toNat := by
    unfold consFirst
    rw [layout.ds, physical_boot_toNat]
  have second : (consSecond st).toNat = 31744 + (st.regs .cx).toNat + 2 := by
    unfold consSecond
    rw [layout.ds, physical_boot_toNat, layout.bx]
    simp only [BitVec.toNat_add, show (2 : Word).toNat = 2 from by decide]
    have bound := layout.heapUpper
    omega
  have firstBound : (consFirst st).toNat + 1 < 1048576 := by
    rw [first]
    have bound := layout.heapUpper
    omega
  have secondBound : (consSecond st).toNat + 1 < 1048576 := by
    rw [second]
    have bound := layout.heapUpper
    omega
  have firstApart := word_interval_apart firstBound
    (show 31744 + (st.regs .cx).toNat ≤ (consFirst st).toNat by rw [first]; omega)
    (show (consFirst st).toNat + 2 ≤ 31744 + (st.regs .cx).toNat + 4 by rw [first]; omega) outside
  have secondApart := word_interval_apart secondBound
    (show 31744 + (st.regs .cx).toNat ≤ (consSecond st).toNat by rw [second]; omega)
    (show (consSecond st).toNat + 2 ≤ 31744 + (st.regs .cx).toNat + 4 by rw [second]; omega) outside
  exact cons_frame firstApart.1 firstApart.2 secondApart.1 secondApart.2

end SectorLisp.X86

#print axioms SectorLisp.X86.word_interval_apart
#print axioms SectorLisp.X86.write16_interval_frame
#print axioms SectorLisp.X86.stack_store_interval_frame
#print axioms SectorLisp.X86.stack_store_lower_byte
#print axioms SectorLisp.X86.cons_interval_frame
