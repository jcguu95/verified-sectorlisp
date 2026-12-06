import SectorLisp.X86.PutCharBiosCall
import SectorLisp.X86.GetTokenPrefix
import SectorLisp.X86.SymbolScanRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- A high scratch prefix survives the actual teletype INT/body/IRET path. It remains
unterminated until the real MOV[DI],BH later supplies the NUL. -/
theorem put_char_bios_prefix {before out : State} {request : TeletypeRequest} {world after : BiosWorld}
    {scratch : Nat} {token : List Byte} (rep : TokenPrefixRep before scratch token)
    (layout : InterruptLayout before) (post : PutCharBiosPost before out request world after)
    (ds : before.segments .ds=0x7c0) (high : 32768≤scratch) : TokenPrefixRep out scratch token := by
  refine ⟨rep.bound,rep.nonzero,?_⟩
  intro i inside
  have point : (physical (before.segments .ds) (BitVec.ofNat 16 (scratch+i))).toNat=31744+scratch+i := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    have bounded := rep.bound
    omega
  have upper := layout.upper
  rw [post.segments,post.bytes _ ⟨by rw [point]; omega,by rw [point]; have bounded := rep.bound; omega,
    Or.inr (by rw [point]; omega)⟩]
  exact rep.bytes i inside

/-- Whole ordered symbol records and the terminal zero survive the selected
teletype firmware when they lie below its real six-byte interrupt save slot.
This keeps name order and first-match lookup rather than only symbol IDs. -/
theorem put_char_bios_symbol_scan {before out : State} {request : TeletypeRequest} {world after : BiosWorld}
    {finish : Nat} {records : List (Nat × List Byte)}
    (rep : SymbolScanRep before 0 records finish) (layout : InterruptLayout before)
    (post : PutCharBiosPost before out request world after) (ds : before.segments .ds=0x7c0)
    (separate : finish<(before.regs .sp).toNat-6) : SymbolScanRep out 0 records finish := by
  refine ⟨rep.chain,?_,?_,rep.bounded⟩
  · intro symbol name member
    have old := rep.names symbol name member
    have extent := symbol_scan_record_bounds rep.chain member
    refine ⟨symbolName_frame old.1 ?_,old.2⟩
    intro i inside
    have point : (physical (before.segments .ds) (BitVec.ofNat 16 (symbol+i))).toNat=31744+symbol+i := by
      rw [ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      have bounded := old.1.bound
      omega
    rw [post.segments]
    exact post.bytes _ ⟨by rw [point]; omega,by rw [point]; omega,Or.inl (by rw [point]; omega)⟩
  · have point : (physical (before.segments .ds) (BitVec.ofNat 16 finish)).toNat=31744+finish := by
      rw [ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      have bounded := rep.bounded
      omega
    rw [post.segments]
    exact (post.bytes _ ⟨by rw [point]; omega,by rw [point]; omega,Or.inl (by rw [point]; omega)⟩).trans rep.terminal

end SectorLisp.X86

#print axioms SectorLisp.X86.put_char_bios_prefix
#print axioms SectorLisp.X86.put_char_bios_symbol_scan
