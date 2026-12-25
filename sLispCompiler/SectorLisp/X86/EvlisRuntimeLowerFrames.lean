import SectorLisp.X86.RuntimeLowerFrames
import SectorLisp.X86.EvlisFrames
import SectorLisp.X86.EvlisTailFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- PUSH the original tail, read the head, and CALL Eval preserve every
lower byte through the common runtime limit. The two stores are below SP. -/
theorem evlis_prep_runtime_lower_frame {before : State} {limit : Nat}
    (entry : before.ip=227) (ds : before.segments .ds=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : limit<32768) (floor : limit<(before.regs .sp).toNat-4) :
    RuntimeLowerFrame before (evlisPrep3 before) limit := by
  refine ⟨(evlis_prep_frame before).2.2.2.2.2.2.1,?_⟩
  intro offset inside
  apply evlis_prep_byte_frame entry ss lower upper
  apply Or.inl
  rw [ds,physical_boot_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

/-- POP the saved tail, PUSH the head value, and CALL Evlis reuse the two
stack slots. Their lowest byte is returnedSPminus2, so the original shared
SPminus4 floor still protects names and the entire future zero suffix. -/
theorem evlis_tail_prep_runtime_lower_frame {before : State} {limit : Nat}
    (entry : before.ip=234) (ds : before.segments .ds=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768)
    (bounded : limit<32768) (floor : limit<(before.regs .sp).toNat-2) :
    RuntimeLowerFrame before (evlisTailPrep3 before) limit := by
  refine ⟨(evlis_tail_prep_frame before).2.2.2.2.2.2.1,?_⟩
  intro offset inside
  apply evlis_tail_prep_byte_frame entry ss lower upper
  apply Or.inl
  rw [ds,physical_boot_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_prep_runtime_lower_frame
#print axioms SectorLisp.X86.evlis_tail_prep_runtime_lower_frame
