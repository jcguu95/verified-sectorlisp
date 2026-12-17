import SectorLisp.X86.RuntimeLowerFrames
import SectorLisp.X86.ApplyPrelude

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- TEST/JNS is read-only; the anonymous-function setup writes only the
two-byte saved function-tail slot. This exact prefix byte frame protects the
full name/spare interval for every admitted dispatch AF. -/
theorem apply_anonymous_runtime_lower_frame {before : State} {limit : Nat}
    (ds : before.segments .ds=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 518≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : limit<32768) (floor : limit<(before.regs .sp).toNat-2) (auxiliary : Bool) :
    RuntimeLowerFrame before (applyAnonymousPrefix auxiliary before) limit := by
  have dispatch := apply_dispatch_frame auxiliary before
  have sourceDs := (congrFun dispatch.segments .ds).trans ds
  have sourceSs := (congrFun dispatch.segments .ss).trans ss
  have stack : (applyDispatch auxiliary before).regs .sp=before.regs .sp := congrFun dispatch.registers .sp
  have sourceLower : 518≤((applyDispatch auxiliary before).regs .sp).toNat := by rw [stack]; exact lower
  have sourceUpper : ((applyDispatch auxiliary before).regs .sp).toNat+1<32768 := by rw [stack]; exact upper
  have actualPrefix : RuntimeLowerFrame (applyDispatch auxiliary before) (applyAnonymousPrefix auxiliary before) limit := by
    refine ⟨(apply_lambda_frame (applyDispatch auxiliary before)).2.2.2.2.2.2.1,?_⟩
    intro offset inside
    apply apply_lambda_byte_frame sourceSs sourceLower sourceUpper
    apply Or.inl
    rw [sourceDs,physical_boot_toNat,stack]
    simp only [BitVec.toNat_ofNat]
    omega
  exact runtime_lower_frame_trans (runtime_lower_frame_readonly (limit := limit) dispatch.memory dispatch.segments) actualPrefix

end SectorLisp.X86

#print axioms SectorLisp.X86.apply_anonymous_runtime_lower_frame
