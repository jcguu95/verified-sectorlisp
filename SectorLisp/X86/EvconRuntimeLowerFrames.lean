import SectorLisp.X86.RuntimeLowerFrames
import SectorLisp.X86.EvconFrames
import SectorLisp.X86.EvconBranches

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The four actual predicate-call instructions write only the saved clauses
and return397 words. Every lower byte through the common limit is preserved. -/
theorem evcon_prep_runtime_lower_frame {before : State} {limit : Nat}
    (entry : before.ip=390) (ds : before.segments .ds=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : limit<32768) (floor : limit<(before.regs .sp).toNat-4) :
    RuntimeLowerFrame before (evconPrep4 before) limit := by
  refine ⟨(evcon_prep_frame before).2.2.2.2.2.2.1,?_⟩
  intro offset inside
  apply evcon_prep_byte_frame entry ss lower upper
  apply Or.inl
  rw [ds,physical_boot_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

/-- POP/TEST/JZ is readonly. The selected PUSH rewrites the old saved-clause
word at predicate-return SP; EvCadr's POP/CDR/CAR is readonly. This protects
all names/spare bytes below that returned SP for every admitted TEST AF. -/
theorem evcon_selected_runtime_lower_frame {before : State} {limit : Nat}
    (ds : before.segments .ds=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768)
    (bounded : limit<32768) (floor : limit<(before.regs .sp).toNat) (auxiliary : Bool) :
    RuntimeLowerFrame before (evconSelectedBody (evconReturnDispatch auxiliary before)) limit := by
  have returned := evcon_return_frame auxiliary before
  let restored := evconReturnDispatch auxiliary before
  have restoredNat : (restored.regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [returned.stack]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have capacity := (before.regs .sp).isLt
    omega
  have restoredDs := (congrFun returned.segments .ds).trans ds
  have restoredSs := (congrFun returned.segments .ss).trans ss
  have pushed : RuntimeLowerFrame restored (evconSelectedPush restored) limit := by
    refine ⟨rfl,?_⟩
    intro offset inside
    apply evcon_selected_push_byte_frame restoredSs (by rw [restoredNat]; omega) (by rw [restoredNat]; omega)
    apply Or.inl
    rw [restoredDs,physical_boot_toNat,restoredNat]
    simp only [BitVec.toNat_ofNat]
    omega
  have body := evcadr_result (evconSelectedPush restored)
  have suffix : RuntimeLowerFrame (evconSelectedPush restored) (evconSelectedBody restored) limit :=
    runtime_lower_frame_readonly body.2.2.2.2.2.2.2.2.1 body.2.2.2.2.2.2.2.2.2.1
  exact runtime_lower_frame_trans (runtime_lower_frame_readonly (limit := limit) returned.memory returned.segments)
    (runtime_lower_frame_trans pushed suffix)

end SectorLisp.X86

#print axioms SectorLisp.X86.evcon_prep_runtime_lower_frame
#print axioms SectorLisp.X86.evcon_selected_runtime_lower_frame
