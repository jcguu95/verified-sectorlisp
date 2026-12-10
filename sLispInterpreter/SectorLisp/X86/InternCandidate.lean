import SectorLisp.X86.InternCandidatePrelude
import SectorLisp.X86.InternCandidateSkip
import SectorLisp.X86.InternMatchReturn

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem candidate_full_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ action tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ action (ih second)

private theorem candidate_full_split {n m : Nat} {before out : State}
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

private theorem candidate_first_nonzero {st : State} {symbol : Nat} {name : List Byte}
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

private structure CandidateCompareReady (st : State) (scratch symbol : Nat)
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
private theorem candidate_compare_ready {before prepared : State} {scratch symbol : Nat}
    {tokenName candidateName : List Byte}
    (token : ScratchTokenRep before scratch tokenName)
    (candidate : SymbolName before symbol candidateName) (nonempty : candidateName ≠ [])
    (saved : loadWord before .ss (before.regs .sp) = BitVec.ofNat 16 scratch)
    (destination : before.regs .di = BitVec.ofNat 16 symbol)
    (count : before.regs .bp = BitVec.ofNat 16 (tokenName.length+1))
    (es : before.segments .es = before.segments .ds)
    (forward : before.flags.direction = false) (loaded : RuntimeCodeLoaded before)
    (post : InternCandidatePreludePost before prepared) :
    CandidateCompareReady prepared scratch symbol tokenName candidateName := by
  have actualNonzero : before.memory (physical (before.segments .ds) (before.regs .di)) ≠ 0 := by
    rw [destination]
    exact candidate_first_nonzero candidate nonempty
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

structure InternCandidateMatchedPost (before out : State) (scratch symbol : Nat) : Prop where
  result : out.regs .ax = BitVec.ofNat 16 symbol
  restored : out.regs .cx = BitVec.ofNat 16 scratch
  returned : out.ip = loadWord before .ss (before.regs .sp+2)
  stack : out.regs .sp = before.regs .sp+4
  registers : ∀ reg, reg ≠ .ax → reg ≠ .cx → reg ≠ .sp → reg ≠ .si → reg ≠ .di →
    out.regs reg = before.regs reg
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

/-- One complete matching candidate from loop197 performs actual setup6 and
matching-return4, restoring the original saved scratch word and returning the
actual caller at SP+2. All admitted ten-instruction traces preserve the full
caller/data frame and carry no BIOS events. First-match search, new-name copy
and initial Intern entry still require separate proofs. -/
theorem intern_candidate_matched_execution {st : State} {scratch symbol : Nat} {name : List Byte}
    (token : ScratchTokenRep st scratch name) (candidate : SymbolName st symbol name)
    (nonempty : name ≠ [])
    (saved : loadWord st .ss (st.regs .sp) = BitVec.ofNat 16 scratch)
    (destination : st.regs .di = BitVec.ofNat 16 symbol)
    (count : st.regs .bp = BitVec.ofNat 16 (name.length+1))
    (es : st.segments .es = st.segments .ds) (forward : st.flags.direction = false)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 197)
    (zero : readByteReg st .bh = 0) (world : BiosWorld) :
    ∃ out : State, ArchitectureCore.Steps 10 st out ∧ BiosExecution 10 st out world world [] ∧
      InternCandidateMatchedPost st out scratch symbol ∧
      (∀ actual, ArchitectureCore.Steps 10 st actual →
        BiosExecution 10 st actual world world [] ∧ InternCandidateMatchedPost st actual scratch symbol) := by
  have compose : ∀ prepared out : State,
      InternCandidatePreludePost st prepared →
      InternMatchedReturnPost prepared out scratch symbol (name.length+1) →
      InternCandidateMatchedPost st out scratch symbol := by
    intro prepared out prep result
    refine ⟨result.result,result.restored,?_,?_,?_,result.memory.trans prep.memory,
      result.segments.trans prep.segments,result.direction.trans prep.direction,
      result.interrupt.trans prep.interrupt,result.trap.trans prep.trap⟩
    · simpa [loadWord,prep.memory,prep.segments,prep.stack] using result.returned
    · rw [result.stack,prep.stack]
    · intro reg notAx notCx notSp notSi notDi
      exact (result.registers reg notCx notSp notSi notDi).trans (prep.registers reg notSi notCx notAx)
  have remaining : ∀ prepared : State, InternCandidatePreludePost st prepared →
      ∃ out : State, ArchitectureCore.Steps 4 prepared out ∧ BiosExecution 4 prepared out world world [] ∧
        InternCandidateMatchedPost st out scratch symbol ∧
        (∀ actual, ArchitectureCore.Steps 4 prepared actual →
          BiosExecution 4 prepared actual world world [] ∧ InternCandidateMatchedPost st actual scratch symbol) := by
    intro prepared prep
    have ready := candidate_compare_ready token candidate nonempty saved destination count es forward loaded prep
    obtain ⟨out,run,bios,result,allActual⟩ := intern_matching_name_return_execution ready.token ready.name
      ready.source ready.destination ready.candidate ready.saved ready.segments ready.count ready.direction
      ready.code ready.entry world
    exact ⟨out,run,bios,compose prepared out prep result,
      fun actual observed => ⟨(allActual actual observed).1,compose prepared actual prep (allActual actual observed).2⟩⟩
  obtain ⟨prepared,prepRun,prepBios,prepPost,allPrep⟩ := intern_candidate_prelude_execution loaded entry zero world
  obtain ⟨out,restRun,restBios,result,allRest⟩ := remaining prepared prepPost
  refine ⟨out,candidate_full_append prepRun restRun,?_,result,?_⟩
  · simpa using bios_execution_append prepBios restBios
  · intro actual observed
    obtain ⟨actualPrepared,observedPrep,observedRest⟩ := candidate_full_split (n := 6) (m := 4) observed
    obtain ⟨actualPrepBios,actualPrepPost⟩ := allPrep actualPrepared observedPrep
    obtain ⟨_,_,_,_,allActualRest⟩ := remaining actualPrepared actualPrepPost
    obtain ⟨actualRestBios,actualPost⟩ := allActualRest actual observedRest
    exact ⟨by simpa using bios_execution_append actualPrepBios actualRestBios,actualPost⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_candidate_matched_execution
