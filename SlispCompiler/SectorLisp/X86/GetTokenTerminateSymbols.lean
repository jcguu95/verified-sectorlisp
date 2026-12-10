import SectorLisp.X86.GetTokenReturn
import SectorLisp.X86.SymbolScanRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- The actual high NUL store preserves the entire ordered symbol table,
including all internal delimiters and the low terminal empty record. -/
theorem get_token_terminate_symbol_scan {st : State} {start finish : Nat} {records : List (Nat × List Byte)}
    (scan : SymbolScanRep st start records finish) (ds : st.segments .ds=0x7c0)
    (high : 32768≤(st.regs .di).toNat) : SymbolScanRep (getTokenTerminate st) start records finish := by
  apply symbol_scan_frame scan
  intro offset inside
  have point : (physical (st.segments .ds) (BitVec.ofNat 16 offset)).toNat=31744+offset := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    have bounded := scan.bounded
    omega
  have target : (physical (st.segments .ds) (st.regs .di)).toNat=31744+(st.regs .di).toNat := by
    rw [ds,physical_boot_toNat]
  change (getTokenTerminate st).memory (physical (st.segments .ds) (BitVec.ofNat 16 offset))=_
  apply get_token_terminate_byte_frame
  intro same
  have numeric := congrArg BitVec.toNat same
  rw [point,target] at numeric
  have bounded := scan.bounded
  omega

/-- The following actual XCHG/RET only reads RAM, retaining that scan. -/
theorem get_token_return_symbol_scan {st : State} {start finish : Nat} {records : List (Nat × List Byte)}
    (scan : SymbolScanRep st start records finish) (ds : st.segments .ds=0x7c0)
    (high : 32768≤(st.regs .di).toNat) : SymbolScanRep (getTokenReturn st) start records finish := by
  have terminated := get_token_terminate_symbol_scan scan ds high
  apply symbol_scan_frame terminated
  intro offset inside
  rfl

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_terminate_symbol_scan
#print axioms SectorLisp.X86.get_token_return_symbol_scan
