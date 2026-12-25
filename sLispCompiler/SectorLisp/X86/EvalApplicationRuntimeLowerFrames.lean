import SectorLisp.X86.RuntimeLowerFrames
import SectorLisp.X86.EvalApplicationFrames
import SectorLisp.X86.EvalApplyFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Three PUSHes and CALL Evlis write only the eight bytes below the original
SP. The complete runtime interval through the shared limit survives. -/
theorem eval_application_prep_runtime_lower_frame {before : State} {limit : Nat}
    (entry : before.ip=429) (ds : before.segments .ds=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : limit<32768) (floor : limit<(before.regs .sp).toNat-8) :
    RuntimeLowerFrame before (evalApplicationPrep4 before) limit := by
  refine ⟨(eval_application_prep_frame before).2.2.2.2.2.2.1,?_⟩
  intro offset inside
  apply eval_application_prep_byte_frame entry ss lower upper
  apply Or.inl
  rw [ds,physical_boot_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

/-- XCHG/POP/CALL consumes the saved function and rewrites only that same
word with return440. It preserves every lower name/spare byte. -/
theorem eval_apply_prep_runtime_lower_frame {before : State} {limit : Nat}
    (entry : before.ip=435) (ds : before.segments .ds=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768)
    (bounded : limit<32768) (floor : limit<(before.regs .sp).toNat) :
    RuntimeLowerFrame before (evalApplyPrep3 before) limit := by
  refine ⟨(eval_apply_prep_frame before).2.2.2.2.2.2.2.2.1,?_⟩
  intro offset inside
  apply eval_apply_prep_byte_frame entry ss lower upper
  apply Or.inl
  rw [ds,physical_boot_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_application_prep_runtime_lower_frame
#print axioms SectorLisp.X86.eval_apply_prep_runtime_lower_frame
