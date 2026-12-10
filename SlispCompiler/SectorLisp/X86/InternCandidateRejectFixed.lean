import SectorLisp.X86.InternCandidatePrelude
import SectorLisp.X86.InternCandidateSkipBudget

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem fixed_rejected_candidate_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ action tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ action (ih second)

private theorem fixed_rejected_candidate_split {n m : Nat} {before out : State}
    (run : ArchitectureCore.Steps (n+m) before out) :
    ∃ middle, ArchitectureCore.Steps n before middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing before with
  | zero => exact ⟨before,.zero _,by simpa only [Nat.zero_add] using run⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) before out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using run
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,prefixRun,suffixRun⟩ := ih tail
      exact ⟨middle,.succ first prefixRun,suffixRun⟩

private theorem fixed_rejected_candidate_first_nonzero {st : State} {symbol : Nat} {name : List Byte}
    (candidate : SymbolName st symbol name) (nonempty : name ≠ []) :
    st.memory (physical (st.segments .ds) (BitVec.ofNat 16 symbol)) ≠ 0 := by
  cases names : name with
  | nil => exact False.elim (nonempty names)
  | cons byte rest =>
    have first := candidate.bytes 0 (by rw [names]; simp)
    have different := candidate.nonzero byte (by rw [names]; simp)
    have actual : st.memory (physical (st.segments .ds) (BitVec.ofNat 16 symbol)) = byte := by
      simpa [names] using first
    intro zero
    exact different (actual.symm.trans zero)

private structure FixedRejectedCandidateCompareReady (st : State) (scratch symbol : Nat)
    (tokenName candidateName : List Byte) : Prop where
  token : ScratchTokenRep st scratch tokenName
  name : SymbolName st symbol candidateName
  code : RuntimeCodeLoaded st
  entry : st.ip = 207
  source : st.regs .si = BitVec.ofNat 16 scratch
  destination : st.regs .di = BitVec.ofNat 16 symbol
  candidate : st.regs .ax = BitVec.ofNat 16 symbol
  saved : loadWord st .ss (st.regs .sp) = BitVec.ofNat 16 scratch
  count : st.regs .cx = BitVec.ofNat 16 (tokenName.length+1)
  segments : st.segments .es = st.segments .ds
  direction : st.flags.direction = false

/-- All comparison premises follow from the six actual setup instructions
and represented nonempty candidate bytes. No chosen branch or match flag is
an input. The saved token pointer and BP count remain real entry words. -/
private theorem fixed_rejected_candidate_compare_ready {before prepared : State} {scratch symbol : Nat}
    {tokenName candidateName : List Byte}
    (token : ScratchTokenRep before scratch tokenName)
    (candidate : SymbolName before symbol candidateName) (nonempty : candidateName ≠ [])
    (saved : loadWord before .ss (before.regs .sp) = BitVec.ofNat 16 scratch)
    (destination : before.regs .di = BitVec.ofNat 16 symbol)
    (count : before.regs .bp = BitVec.ofNat 16 (tokenName.length+1))
    (es : before.segments .es = before.segments .ds)
    (forward : before.flags.direction = false) (loaded : RuntimeCodeLoaded before)
    (post : InternCandidatePreludePost before prepared) :
    FixedRejectedCandidateCompareReady prepared scratch symbol tokenName candidateName := by
  have actualNonzero : before.memory (physical (before.segments .ds) (before.regs .di)) ≠ 0 := by
    rw [destination]
    exact fixed_rejected_candidate_first_nonzero candidate nonempty
  refine ⟨?_,?_,?_,?_,post.source.trans saved,
    (post.registers .di (by decide) (by decide) (by decide)).trans destination,
    post.candidate.trans destination,?_,post.counter.trans count,?_,post.direction.trans forward⟩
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
    exact loaded
  · rw [post.entry]
    simp only [if_neg actualNonzero]
  · simpa [loadWord,post.memory,post.segments,post.stack] using saved
  · rw [post.segments]
    exact es

/-- The whole actual rejected candidate with an explicit first-difference
cursor determined by equal prior bytes and the first unequal byte. These
input-byte premises must be derived by the ordered search proof; no proposed
machine result, selected flags or recursive machine hypothesis is assumed.
The fixed11+2*(name.length-matchedBytes+1) count is therefore shared by all
states representing those same bytes, for every admitted auxiliary action. -/
theorem intern_candidate_rejected_fixed_execution {st : State} {scratch symbol : Nat}
    {tokenName candidateName : List Byte} {matchedBytes : Nat}
    (token : ScratchTokenRep st scratch tokenName) (candidate : SymbolName st symbol candidateName)
    (nonempty : candidateName ≠ [])
    (inside : matchedBytes < tokenName.length+1) (cursorBound : matchedBytes ≤ candidateName.length)
    (prefixBytes : ∀ i, i < matchedBytes →
      st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+i))) =
        st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+i))))
    (differentBytes : st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (scratch+matchedBytes))) ≠
      st.memory (physical (st.segments .ds) (BitVec.ofNat 16 (symbol+matchedBytes))))
    (saved : loadWord st .ss (st.regs .sp) = BitVec.ofNat 16 scratch)
    (destination : st.regs .di = BitVec.ofNat 16 symbol)
    (count : st.regs .bp = BitVec.ofNat 16 (tokenName.length+1))
    (lengthBound : tokenName.length+1 < 65536)
    (es : st.segments .es = st.segments .ds) (forward : st.flags.direction = false)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 197)
    (zero : readByteReg st .bh = 0) (world : BiosWorld) :
    ∃ out : State, ArchitectureCore.Steps (11+2*(candidateName.length-matchedBytes+1)) st out ∧
      BiosExecution (11+2*(candidateName.length-matchedBytes+1)) st out world world [] ∧
      InternCandidateSkipPost st out (symbol+candidateName.length+1) ∧
      (∀ actual, ArchitectureCore.Steps (11+2*(candidateName.length-matchedBytes+1)) st actual →
        BiosExecution (11+2*(candidateName.length-matchedBytes+1)) st actual world world [] ∧
          InternCandidateSkipPost st actual (symbol+candidateName.length+1)) := by
  have compose : ∀ prepared out : State,
      InternCandidatePreludePost st prepared →
      InternCandidateSkipPost prepared out (symbol+candidateName.length+1) →
      InternCandidateSkipPost st out (symbol+candidateName.length+1) := by
    intro prepared out prep result
    refine ⟨result.entry,result.destination,result.ax,?_,result.memory.trans prep.memory,
      result.segments.trans prep.segments,result.direction.trans prep.direction,
      result.interrupt.trans prep.interrupt,result.trap.trans prep.trap⟩
    intro reg notDi notAx notSi notCx
    exact (result.registers reg notDi notAx notSi notCx).trans (prep.registers reg notSi notCx notAx)
  have remaining : ∀ prepared : State, InternCandidatePreludePost st prepared →
      ∃ out : State, ArchitectureCore.Steps (5+2*(candidateName.length-matchedBytes+1)) prepared out ∧
        BiosExecution (5+2*(candidateName.length-matchedBytes+1)) prepared out world world [] ∧
        InternCandidateSkipPost st out (symbol+candidateName.length+1) ∧
        (∀ actual, ArchitectureCore.Steps (5+2*(candidateName.length-matchedBytes+1)) prepared actual →
          BiosExecution (5+2*(candidateName.length-matchedBytes+1)) prepared actual world world [] ∧
            InternCandidateSkipPost st actual (symbol+candidateName.length+1)) := by
    intro prepared prep
    have ready := fixed_rejected_candidate_compare_ready token candidate nonempty saved destination count es forward loaded prep
    have compareMatching : CompareBytesEqual prepared matchedBytes := by
      intro i bounded
      simpa only [ready.source,ready.destination,ready.segments,BitVec.ofNat_add_ofNat,
        prep.memory,prep.segments] using prefixBytes i bounded
    have compareDifferent : prepared.memory
        (physical (prepared.segments .ds) (prepared.regs .si+BitVec.ofNat 16 matchedBytes)) ≠
        prepared.memory (physical (prepared.segments .es) (prepared.regs .di+BitVec.ofNat 16 matchedBytes)) := by
      simpa only [ready.source,ready.destination,ready.segments,BitVec.ofNat_add_ofNat,
        prep.memory,prep.segments] using differentBytes
    obtain ⟨out,run,bios,result,allActual⟩ := intern_candidate_skip_fixed_execution ready.name ready.destination
      ready.segments inside cursorBound lengthBound ready.count compareMatching compareDifferent ready.direction
      ready.code ready.entry world
    exact ⟨out,run,bios,compose prepared out prep result,
      fun actual observed => ⟨(allActual actual observed).1,compose prepared actual prep (allActual actual observed).2⟩⟩
  obtain ⟨prepared,prepRun,prepBios,prepPost,allPrep⟩ := intern_candidate_prelude_execution loaded entry zero world
  obtain ⟨out,restRun,restBios,result,allRest⟩ := remaining prepared prepPost
  have cost : 11+2*(candidateName.length-matchedBytes+1) = 6+(5+2*(candidateName.length-matchedBytes+1)) := by omega
  refine ⟨out,?_,?_,result,?_⟩
  · rw [cost]
    exact fixed_rejected_candidate_append prepRun restRun
  · rw [cost]
    simpa using bios_execution_append prepBios restBios
  · intro actual observed
    rw [cost] at observed
    obtain ⟨actualPrepared,observedPrep,observedRest⟩ :=
      fixed_rejected_candidate_split (n := 6) (m := 5+2*(candidateName.length-matchedBytes+1)) observed
    obtain ⟨actualPrepBios,actualPrepPost⟩ := allPrep actualPrepared observedPrep
    obtain ⟨_,_,_,_,allActualRest⟩ := remaining actualPrepared actualPrepPost
    obtain ⟨actualRestBios,actualPost⟩ := allActualRest actual observedRest
    constructor
    · rw [cost]
      simpa using bios_execution_append actualPrepBios actualRestBios
    · exact actualPost

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_candidate_rejected_fixed_execution
