import SectorLisp.X86.InternCandidatePrelude
import SectorLisp.X86.InternTokenCompare

namespace SectorLisp.X86
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

structure InternCandidateCompareResources (st : State) (scratch symbol : Nat)
    (tokenName candidateName : List Byte) : Prop where
  token : ScratchTokenRep st scratch tokenName
  name : SymbolName st symbol candidateName
  code : RuntimeCodeLoaded st
  entry : st.ip=207
  source : st.regs .si=BitVec.ofNat 16 scratch
  destination : st.regs .di=BitVec.ofNat 16 symbol
  candidateWord : st.regs .ax=BitVec.ofNat 16 symbol
  saved : loadWord st .ss (st.regs .sp)=BitVec.ofNat 16 scratch
  counter : st.regs .cx=BitVec.ofNat 16 (tokenName.length+1)
  segments : st.segments .es=st.segments .ds
  direction : st.flags.direction=false

theorem intern_symbol_first_byte_nonzero {st : State} {symbol : Nat} {name : List Byte}
    (rep : SymbolName st symbol name) (nonempty : name≠[]) :
    st.memory (physical (st.segments .ds) (BitVec.ofNat 16 symbol))≠0 := by
  cases names : name with
  | nil => exact False.elim (nonempty names)
  | cons byte rest =>
    have first := rep.bytes 0 (by rw [names]; simp)
    have different := rep.nonzero byte (by rw [names]; simp)
    have actual : st.memory (physical (st.segments .ds) (BitVec.ofNat 16 symbol))=byte := by
      simpa [names] using first
    intro zero
    exact different (actual.symm.trans zero)

/-- Transfer initial RAM/stack representations through the actual setup
frame. Callers derive this setup frame from their observed execution;
this lemma does not assume a matching flag or successful name result. -/
theorem intern_candidate_compare_resources {before prepared : State} {scratch symbol : Nat}
    {tokenName candidateName : List Byte}
    (token : ScratchTokenRep before scratch tokenName) (candidate : SymbolName before symbol candidateName)
    (nonempty : candidateName≠[])
    (saved : loadWord before .ss (before.regs .sp)=BitVec.ofNat 16 scratch)
    (destination : before.regs .di=BitVec.ofNat 16 symbol)
    (counter : before.regs .bp=BitVec.ofNat 16 (tokenName.length+1))
    (es : before.segments .es=before.segments .ds) (forward : before.flags.direction=false)
    (code : RuntimeCodeLoaded before) (post : InternCandidatePreludePost before prepared) :
    InternCandidateCompareResources prepared scratch symbol tokenName candidateName := by
  have actualNonzero : before.memory (physical (before.segments .ds) (before.regs .di))≠0 := by
    rw [destination]
    exact intern_symbol_first_byte_nonzero candidate nonempty
  refine ⟨?_,?_,?_,?_,post.source.trans saved,
    (post.registers .di (by decide) (by decide) (by decide)).trans destination,
    post.candidate.trans destination,?_,post.counter.trans counter,?_,post.direction.trans forward⟩
  · refine ⟨token.bound,token.nonzero,?_,?_⟩
    · intro i inside
      rw [post.memory,post.segments]
      exact token.bytes i inside
    · rw [post.memory,post.segments]
      exact token.terminator
  · apply symbolName_frame candidate
    intro i inside
    rw [post.memory,post.segments]
  · unfold RuntimeCodeLoaded
    rw [post.memory,post.segments]
    exact code
  · rw [post.entry]
    simp only [if_neg actualNonzero]
  · simpa [loadWord,post.memory,post.segments,post.stack] using saved
  · rw [post.segments]
    exact es

end SectorLisp.X86
#print axioms SectorLisp.X86.intern_symbol_first_byte_nonzero
#print axioms SectorLisp.X86.intern_candidate_compare_resources
