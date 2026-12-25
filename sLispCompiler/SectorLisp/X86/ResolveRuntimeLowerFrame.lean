import SectorLisp.X86.RuntimeLowerFrames
import SectorLisp.X86.ResolveFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The actual PUSH SI329 and CALL Assoc330 write only the four bytes
immediately below the original SP. Every lower byte through the common reader
limit is preserved, including both old names and the future zero suffix. -/
theorem resolve_call_runtime_lower_frame {before : State} {limit : Nat}
    (entry : before.ip=329) (ds : before.segments .ds=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : limit<32768) (floor : limit<(before.regs .sp).toNat-4) :
    RuntimeLowerFrame before (resolveCall before) limit := by
  refine ⟨(resolve_call_registers before).2.2.1,?_⟩
  intro offset inside
  apply resolve_call_byte_frame entry ss lower upper
  apply Or.inl
  rw [ds,physical_boot_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

end SectorLisp.X86

#print axioms SectorLisp.X86.resolve_call_runtime_lower_frame
