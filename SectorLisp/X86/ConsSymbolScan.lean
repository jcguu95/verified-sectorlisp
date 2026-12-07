import SectorLisp.X86.SymbolScanRep
import SectorLisp.X86.GcFootprint

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Cons's actual four-byte heap write is above every bounded name-table
record and its terminal empty byte. All symbol spellings and first-match
order remain represented, including their internal NUL terminators. -/
theorem cons_symbol_scan {st : State} {start finish : Nat}
    {records : List (Nat × List Byte)} (scan : SymbolScanRep st start records finish)
    (layout : ConsLayout st) : SymbolScanRep (cons6 st) start records finish := by
  apply symbol_scan_frame scan
  intro offset inside
  change (cons6 st).memory (physical (st.segments .ds) (BitVec.ofNat 16 offset))=
    st.memory (physical (st.segments .ds) (BitVec.ofNat 16 offset))
  apply cons_interval_frame layout
  apply Or.inl
  rw [layout.ds,physical_boot_toNat]
  simp only [BitVec.toNat_ofNat]
  have bounded := scan.bounded
  have heapLower := layout.heapLower
  omega

end SectorLisp.X86

#print axioms SectorLisp.X86.cons_symbol_scan
