import SectorLisp.X86.InternScanLoop

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- Intern's DEC after a mismatch starts the scan inside a candidate name,
possibly exactly at its NUL. The remaining represented suffix, rather than
the entire name, determines the real scan bytes and its length. -/
theorem symbol_name_nul_scan_suffix {st : State} {offset cursor : Nat} {name : List Byte}
    (rep : SymbolName st offset name) (inside : cursor ≤ name.length)
    (destination : st.regs .di = BitVec.ofNat 16 (offset+cursor))
    (segment : st.segments .es = st.segments .ds) :
    NulScanBytes st (name.length-cursor) := by
  constructor
  · intro i remaining
    have index : cursor+i < name.length := by omega
    have value : st.memory (physical (st.segments .ds)
        (BitVec.ofNat 16 (offset+cursor+i))) = name[cursor+i] := by
      simpa only [Nat.add_assoc] using rep.bytes (cursor+i) index
    simp only [destination,segment,BitVec.ofNat_add_ofNat]
    rw [value]
    exact rep.nonzero name[cursor+i] (List.getElem_mem index)
  · have index : offset+cursor+(name.length-cursor) = offset+name.length := by omega
    simpa only [destination,segment,BitVec.ofNat_add_ofNat,index] using rep.terminator

/-- From the actual scan entry214 at any represented candidate suffix, the
fixed SCASB/JNE loop reaches217 just after that candidate's NUL. Its cost is
2*(remaining bytes+1); every admitted trace preserves the BIOS world and
caller/memory frame. REPE mismatch, DEC/XOR and the next candidate loop are
still separate obligations, not implicit premises hidden in this theorem. -/
theorem intern_candidate_suffix_scan_execution {st : State} {offset cursor : Nat} {name : List Byte}
    (rep : SymbolName st offset name) (inside : cursor ≤ name.length)
    (destination : st.regs .di = BitVec.ofNat 16 (offset+cursor))
    (segment : st.segments .es = st.segments .ds)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 214)
    (forward : st.flags.direction = false) (zero : readByteReg st .al = 0) (world : BiosWorld) :
    ∃ out : State, ArchitectureCore.Steps (2*(name.length-cursor+1)) st out ∧
      BiosExecution (2*(name.length-cursor+1)) st out world world [] ∧
      InternScanLoopPost st out (name.length-cursor) ∧
      out.regs .di = BitVec.ofNat 16 (offset+name.length+1) ∧
      (∀ actual, ArchitectureCore.Steps (2*(name.length-cursor+1)) st actual →
        BiosExecution (2*(name.length-cursor+1)) st actual world world [] ∧
          InternScanLoopPost st actual (name.length-cursor) ∧
          actual.regs .di = BitVec.ofNat 16 (offset+name.length+1)) := by
  have finish : ∀ out, InternScanLoopPost st out (name.length-cursor) →
      out.regs .di = BitVec.ofNat 16 (offset+name.length+1) := by
    intro out post
    rw [post.destination,destination,BitVec.ofNat_add_ofNat]
    congr 1
    omega
  obtain ⟨out,run,bios,post,all⟩ := intern_nul_scan_execution (name.length-cursor) st
    (symbol_name_nul_scan_suffix rep inside destination segment) loaded entry forward zero world
  refine ⟨out,run,bios,post,finish out post,?_⟩
  intro actual observed
  obtain ⟨actualBios,actualPost⟩ := all actual observed
  exact ⟨actualBios,actualPost,finish actual actualPost⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.symbol_name_nul_scan_suffix
#print axioms SectorLisp.X86.intern_candidate_suffix_scan_execution
