import SectorLisp.X86.InternCopyBytes
import SectorLisp.X86.SymbolScanRep

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Appending one physical NUL-delimited record advances the logical frontier
by its name length plus NUL. Offsets remain concrete and duplicate spellings
are not collapsed. -/
theorem intern_symbol_chain_append {start finish : Nat} {records : List (Nat × List Byte)} {token : List Byte}
    (chain : initialSymbolChain start records finish = true) :
    initialSymbolChain start (records++[(finish,token)]) (finish+token.length+1) = true := by
  revert chain
  induction records generalizing start with
  | nil =>
    intro chain
    have same : start=finish := by simpa only [initialSymbolChain,beq_iff_eq] using chain
    simp [initialSymbolChain,same]
  | cons head rest ih =>
    intro chain
    rcases head with ⟨offset,name⟩
    have parsed : offset=start ∧ initialSymbolChain (start+name.length+1) rest finish = true := by
      simpa only [initialSymbolChain,Bool.and_eq_true,beq_iff_eq] using chain
    simp only [List.cons_append,initialSymbolChain]
    rw [parsed.1]
    simpa using ih parsed.2

/-- Actual REP stores append the represented token to the ordered symbol
chain, retain every old record byte, and preserve the explicit next empty
frontier byte. No table post-state or zero-filled RAM oracle is an input. -/
theorem intern_copy_symbol_scan {st : State} {scratch start finish : Nat} {token : List Byte}
    {records : List (Nat × List Byte)} (scan : SymbolScanRep st start records finish)
    (tokenRep : ScratchTokenRep st scratch token) (nonempty : token ≠ [])
    (source : st.regs .si = BitVec.ofNat 16 scratch)
    (destination : st.regs .di = BitVec.ofNat 16 finish)
    (count : st.regs .cx = BitVec.ofNat 16 (token.length+1))
    (forward : st.flags.direction = false) (ds : st.segments .ds = 0x7c0) (es : st.segments .es = 0x7c0)
    (order : finish ≤ scratch) (sourceEnd : scratch+token.length+1 < 65536)
    (destinationEnd : finish+token.length+1 < 32768)
    (empty : st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (finish+token.length+1))) = 0) :
    SymbolScanRep (internCopy st) start (records++[(finish,token)]) (finish+token.length+1) := by
  have copiedName := intern_copy_symbol_name tokenRep source destination count forward ds es order sourceEnd destinationEnd
  have segments : (internCopy st).segments = st.segments := by
    rw [internCopy,execute_repMovsb]
    exact repMovsbData_segments st
  refine ⟨intern_symbol_chain_append scan.chain,?_,
    intern_copy_empty_frontier source destination count forward ds es sourceEnd destinationEnd empty,destinationEnd⟩
  intro offset name member
  rcases List.mem_append.mp member with old | fresh
  · have represented := scan.names offset name old
    have bounds := symbol_scan_record_bounds scan.chain old
    refine ⟨symbolName_frame represented.1 ?_,represented.2⟩
    intro i inside
    have point : (physical (st.segments .ds) (BitVec.ofNat 16 (offset+i))).toNat = 31744+offset+i := by
      rw [ds,physical_boot_toNat]
      simp only [BitVec.toNat_ofNat]
      have nameBound := represented.1.bound
      omega
    rw [segments]
    exact intern_copy_byte_frame source destination count forward ds es sourceEnd destinationEnd (Or.inl (by rw [point]; omega))
  · have same : (offset,name)=(finish,token) := by simpa using fresh
    cases same
    exact ⟨copiedName,nonempty⟩

/-- If a name was absent from the old ordered list, appending its actual
record makes that new offset the first match. This does not alter the meaning
of pre-existing duplicate spellings. -/
theorem first_initial_name_append_new {records : List (Nat × List Byte)} {token : List Byte} {finish : Nat}
    (missing : firstInitialName token records = none) :
    firstInitialName token (records++[(finish,token)]) = some finish := by
  revert missing
  induction records with
  | nil => intro missing; simp [firstInitialName]
  | cons head rest ih =>
    intro missing
    rcases head with ⟨offset,name⟩
    by_cases equal : name=token
    · simp [firstInitialName,equal] at missing
    · have later : firstInitialName token rest = none := by simpa only [firstInitialName,if_neg equal] using missing
      simpa only [List.cons_append,firstInitialName,if_neg equal] using ih later

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_symbol_chain_append
#print axioms SectorLisp.X86.intern_copy_symbol_scan
#print axioms SectorLisp.X86.first_initial_name_append_new
