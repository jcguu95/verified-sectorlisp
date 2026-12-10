import SectorLisp.X86.InternTokenCompare
import SectorLisp.X86.InternMismatch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem compare_first_different (count : Nat) (st : State)
    (different : ¬ CompareBytesEqual st count) :
    ∃ matchedLength, matchedLength < count ∧ CompareBytesEqual st matchedLength ∧
      st.memory (physical (st.segments .ds) (st.regs .si+BitVec.ofNat 16 matchedLength)) ≠
        st.memory (physical (st.segments .es) (st.regs .di+BitVec.ofNat 16 matchedLength)) := by
  classical
  induction count with
  | zero =>
    apply False.elim
    apply different
    intro i bound
    omega
  | succ count ih =>
    by_cases earlier : CompareBytesEqual st count
    · refine ⟨count,by omega,earlier,?_⟩
      intro equal
      apply different
      intro i bound
      by_cases beforeLast : i < count
      · exact earlier i beforeLast
      · have last : i = count := by omega
        subst i
        exact equal
    · obtain ⟨matchedLength,inside,matching,mismatch⟩ := ih earlier
      exact ⟨matchedLength,by omega,matching,mismatch⟩

/-- Equality of actual bytes through the token's NUL determines equal
represented spellings, including their lengths. The candidate's first NUL
cannot occur earlier or later because represented body bytes are nonzero. -/
theorem intern_token_compared_names_equal {st : State} {scratch symbol : Nat}
    {tokenName candidateName : List Byte}
    (token : ScratchTokenRep st scratch tokenName) (candidate : SymbolName st symbol candidateName)
    (source : st.regs .si = BitVec.ofNat 16 scratch)
    (destination : st.regs .di = BitVec.ofNat 16 symbol)
    (es : st.segments .es = st.segments .ds)
    (matching : CompareBytesEqual st (tokenName.length+1)) : tokenName = candidateName := by
  have compared : ∀ i, i < tokenName.length+1 →
      st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+i))) =
        st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+i))) := by
    intro i inside
    simpa only [source,destination,es,BitVec.ofNat_add_ofNat] using matching i inside
  have lengthEqual : tokenName.length = candidateName.length := by
    have notShort : ¬ tokenName.length < candidateName.length := by
      intro shorter
      have equal := compared tokenName.length (by omega)
      rw [token.terminator,candidate.bytes tokenName.length shorter] at equal
      exact (candidate.nonzero candidateName[tokenName.length] (List.getElem_mem shorter)) equal.symm
    have notLong : ¬ candidateName.length < tokenName.length := by
      intro shorter
      have equal := compared candidateName.length (by omega)
      rw [token.bytes candidateName.length shorter,candidate.terminator] at equal
      exact (token.nonzero tokenName[candidateName.length] (List.getElem_mem shorter)) equal
    omega
  apply List.ext_getElem
  · exact lengthEqual
  · intro i tokenInside candidateInside
    exact (token.bytes i tokenInside).symm.trans
      ((compared i (by omega)).trans (candidate.bytes i candidateInside))

/-- Different represented names derive a first actual mismatch within the
token's counted bytes and no later than the candidate NUL. This supplies the
cursor bound needed after Intern's DEC for its remaining-name SCASB loop. -/
theorem intern_token_first_mismatch {st : State} {scratch symbol : Nat}
    {tokenName candidateName : List Byte}
    (token : ScratchTokenRep st scratch tokenName) (candidate : SymbolName st symbol candidateName)
    (source : st.regs .si = BitVec.ofNat 16 scratch)
    (destination : st.regs .di = BitVec.ofNat 16 symbol)
    (es : st.segments .es = st.segments .ds) (namesDifferent : tokenName ≠ candidateName) :
    ∃ matchedLength, matchedLength < tokenName.length+1 ∧ matchedLength ≤ candidateName.length ∧
      CompareBytesEqual st matchedLength ∧
      st.memory (physical (st.segments .ds) (st.regs .si+BitVec.ofNat 16 matchedLength)) ≠
        st.memory (physical (st.segments .es) (st.regs .di+BitVec.ofNat 16 matchedLength)) := by
  have notMatching : ¬ CompareBytesEqual st (tokenName.length+1) := by
    intro matching
    exact namesDifferent (intern_token_compared_names_equal token candidate source destination es matching)
  obtain ⟨matchedLength,inside,matching,different⟩ := compare_first_different (tokenName.length+1) st notMatching
  have candidateBound : matchedLength ≤ candidateName.length := by
    by_cases outside : matchedLength ≤ candidateName.length
    · exact outside
    · apply False.elim
      have beforeMismatch : candidateName.length < matchedLength := by omega
      have tokenInside : candidateName.length < tokenName.length := by omega
      have atCandidateNul := matching candidateName.length beforeMismatch
      simp only [source,destination,es,BitVec.ofNat_add_ofNat] at atCandidateNul
      rw [token.bytes candidateName.length tokenInside,candidate.terminator] at atCandidateNul
      exact (token.nonzero tokenName[candidateName.length] (List.getElem_mem tokenInside)) atCandidateNul
  exact ⟨matchedLength,inside,candidateBound,matching,different⟩

/-- Different represented spellings cause the actual REPE207 to stop after
their first differing byte, with derived false ZF and remaining CX. The
16-bit repetition-count bound is explicit: a 65536-byte token count would
wrap CX to zero. Every admitted one-step trace has the result and no BIOS
events. No search result, mismatch cursor or machine output is assumed. -/
theorem intern_token_mismatch_execution {st : State} {scratch symbol : Nat}
    {tokenName candidateName : List Byte}
    (token : ScratchTokenRep st scratch tokenName) (candidate : SymbolName st symbol candidateName)
    (source : st.regs .si = BitVec.ofNat 16 scratch)
    (destination : st.regs .di = BitVec.ofNat 16 symbol)
    (es : st.segments .es = st.segments .ds) (namesDifferent : tokenName ≠ candidateName)
    (lengthBound : tokenName.length+1 < 65536)
    (counter : st.regs .cx = BitVec.ofNat 16 (tokenName.length+1))
    (forward : st.flags.direction = false) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 207) (world : BiosWorld) :
    ∃ (matchedLength : Nat) (out : State), matchedLength < tokenName.length+1 ∧ matchedLength ≤ candidateName.length ∧
      ArchitectureCore.Steps 1 st out ∧ BiosExecution 1 st out world world [] ∧
      InternMismatchPost st out matchedLength (tokenName.length+1) ∧
      (∀ actual, ArchitectureCore.Steps 1 st actual →
        BiosExecution 1 st actual world world [] ∧ InternMismatchPost st actual matchedLength (tokenName.length+1)) := by
  obtain ⟨matchedLength,inside,candidateBound,matching,different⟩ :=
    intern_token_first_mismatch token candidate source destination es namesDifferent
  obtain ⟨out,run,bios,post,all⟩ := intern_compare_mismatch_execution loaded entry inside
    lengthBound forward counter matching different world
  exact ⟨matchedLength,out,inside,candidateBound,run,bios,post,all⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_token_compared_names_equal
#print axioms SectorLisp.X86.intern_token_first_mismatch
#print axioms SectorLisp.X86.intern_token_mismatch_execution
