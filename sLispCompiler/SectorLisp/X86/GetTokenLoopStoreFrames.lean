import SectorLisp.X86.GetTokenStoreFrames
import SectorLisp.X86.GetTokenLoopDispatch
import SectorLisp.X86.SymbolScanRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- A high token STOSB preserves the complete ordered low symbol scan,
including every internal NUL and the terminal empty record. No search result
or table frame is supplied as a machine-execution hypothesis. -/
theorem get_token_store_symbol_scan {st : State} {start finish : Nat} {records : List (Nat × List Byte)}
    (scan : SymbolScanRep st start records finish) (ds : st.segments .ds=0x7c0)
    (es : st.segments .es=0x7c0) (high : 32768≤(st.regs .di).toNat) :
    SymbolScanRep (getTokenStore st) start records finish := by
  apply symbol_scan_frame scan
  intro offset inside
  have point : (physical (st.segments .ds) (BitVec.ofNat 16 offset)).toNat=31744+offset := by
    rw [ds,physical_boot_toNat]
    simp only [BitVec.toNat_ofNat]
    have bound := scan.bounded
    omega
  have target : (physical (st.segments .es) (st.regs .di)).toNat=31744+(st.regs .di).toNat := by
    rw [es,physical_boot_toNat]
  change (getTokenStore st).memory (physical (st.segments .ds) (BitVec.ofNat 16 offset))=_
  apply get_token_store_byte_frame
  intro equal
  have numeric := congrArg BitVec.toNat equal
  rw [point,target] at numeric
  have bound := scan.bounded
  omega

/-- The actual88/90/92 dispatch only reads RAM. Transport the whole ordered
scan even though AX and comparison flags change. -/
theorem get_token_loop_dispatch_symbol_scan {before out : State} {start finish : Nat}
    {records : List (Nat × List Byte)} (scan : SymbolScanRep before start records finish)
    (post : GetTokenLoopDispatchPost before out) : SymbolScanRep out start records finish := by
  apply symbol_scan_frame scan
  intro offset inside
  rw [post.memory,post.segments]

/-- The same read-only prefix preserves both bytes of every caller word;
this statement permits an arbitrary segment/offset, without a stack oracle. -/
theorem get_token_loop_dispatch_word {before out : State} (post : GetTokenLoopDispatchPost before out)
    (segment : Segment) (offset : Word) : loadWord out segment offset=loadWord before segment offset := by
  simp only [loadWord,post.memory,post.segments]

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_store_symbol_scan
#print axioms SectorLisp.X86.get_token_loop_dispatch_symbol_scan
#print axioms SectorLisp.X86.get_token_loop_dispatch_word
