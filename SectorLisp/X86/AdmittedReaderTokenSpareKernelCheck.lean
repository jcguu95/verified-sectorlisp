import SectorLisp.X86.RuntimeSpareRep
import SectorLisp.X86.GetObjectDispatch

namespace SectorLisp.X86.FirmwareAdmittedReadTokenSparePostDraft

/- SOURCE_ONLY / UNCOMPILED. The frame is produced by actual caller111;
spare and floor are existing original RuntimeApplyEntry room/representation
fields. Neither next-empty byte nor Intern success is a new input oracle. -/
theorem read_token_return_original_spare_bytes
    {before out : State} {frontier limit : Nat}
    (spare : ReaderSpareBytes before frontier limit)
    (segments : out.segments=before.segments) (ds : before.segments .ds=0x7c0)
    (floor : limit<(before.regs .sp).toNat-10)
    (frame : ∀ point : Address, 31744≤point.toNat → point.toNat<97280 →
      point.toNat<31744+((before.regs .sp).toNat-10) →
      out.memory point=before.memory point) : ReaderSpareBytes out frontier limit := by
  apply reader_spare_byte_frame spare segments
  intro offset above below
  have point : (physical (before.segments .ds) (BitVec.ofNat 16 offset)).toNat=31744+offset := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    have bounded := spare.bounded
    omega
  exact frame _ (by rw [point]; omega) (by rw [point]; have bounded:=spare.bounded; omega)
    (by rw [point]; omega)

theorem read_token_dispatch_original_spare_bytes
    {before out : State} {frontier limit : Nat}
    (spare : ReaderSpareBytes before frontier limit)
    (post : GetObjectDispatchPost before out) : ReaderSpareBytes out frontier limit :=
  reader_spare_readonly_frame spare post.memory post.segments

end SectorLisp.X86.FirmwareAdmittedReadTokenSparePostDraft

#print axioms SectorLisp.X86.FirmwareAdmittedReadTokenSparePostDraft.read_token_return_original_spare_bytes
#print axioms SectorLisp.X86.FirmwareAdmittedReadTokenSparePostDraft.read_token_dispatch_original_spare_bytes
