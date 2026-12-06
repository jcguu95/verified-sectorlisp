import SectorLisp.X86.GetTokenKeyboardFrames
import SectorLisp.X86.SymbolScanRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The low byte of the actual scan/ASCII word is the processed ASCII byte. -/
theorem bios_key_word_low (key : BiosKey) : BitVec.ofNat 8 key.word.toNat=key.ascii := by
  apply BitVec.eq_of_toNat_eq
  have asciiBound := key.ascii.isLt
  have scanBound := key.scan.isLt
  simp only [BiosKey.word,BitVec.toNat_ofNat]
  omega

theorem get_token_keyboard_ascii {before out : State} {key : BiosKey} {world after : BiosWorld}
    (post : GetTokenKeyboardPost before out key world after) : readByteReg out .al=key.ascii := by
  change BitVec.ofNat 8 ((out.regs .ax).toNat/1)=key.ascii
  rw [post.result]
  simpa only [Nat.div_one] using bios_key_word_low key

/-- The real keyboard service preserves all ordered symbol records and its
terminal empty byte below the actual interrupt save slot. -/
theorem get_token_keyboard_symbol_scan {before out : State} {key : BiosKey} {world after : BiosWorld}
    {finish : Nat} {records : List (Nat × List Byte)}
    (rep : SymbolScanRep before 0 records finish) (layout : InterruptLayout before)
    (post : GetTokenKeyboardPost before out key world after) (ds : before.segments .ds=0x7c0)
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

#print axioms SectorLisp.X86.bios_key_word_low
#print axioms SectorLisp.X86.get_token_keyboard_ascii
#print axioms SectorLisp.X86.get_token_keyboard_symbol_scan
