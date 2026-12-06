import SectorLisp.X86.InternCandidateSkip

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem skip_budget_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ArchitectureCore.Steps.succ instruction (ih second)

private theorem skip_budget_split {n m : Nat} {before out : State}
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

private theorem skip_budget_word_decrement (offset : Nat) (bound : offset+1 < 65536) :
    BitVec.ofNat 16 (offset+1)-1 = BitVec.ofNat 16 offset := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 16 (offset+1)-BitVec.ofNat 16 1).toNat = (BitVec.ofNat 16 offset).toNat
  have decrement : (BitVec.ofNat 16 (offset+1)-BitVec.ofNat 16 1).toNat =
      (BitVec.ofNat 16 (offset+1)).toNat-1 :=
    word_decrement_toNat (BitVec.ofNat 16 (offset+1)) 1 (by simp only [BitVec.toNat_ofNat]; omega)
  rw [decrement]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem skip_budget_compare_registers (count : Nat) (st : State) (reg : Reg)
    (notSi : reg ≠ .si) (notDi : reg ≠ .di) (notCx : reg ≠ .cx) :
    (repeCmpsbLoop count st).regs reg = st.regs reg := by
  induction count generalizing st with
  | zero => rfl
  | succ count ih =>
    let compared := setReg (cmpsbData st) .cx (st.regs .cx-1)
    have registers : compared.regs reg = st.regs reg := by
      simp [compared,cmpsbData,setReg,setFlags,notSi,notDi,notCx]
    have action : repeCmpsbLoop (count+1) st =
        if compared.flags.zero then repeCmpsbLoop count compared else compared := rfl
    by_cases equal : compared.flags.zero = true
    · rw [action,if_pos equal]
      exact (ih compared).trans registers
    · rw [action,if_neg equal]
      exact registers

private theorem skip_budget_compare_actual_registers {st out : State}
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 207)
    (run : ArchitectureCore.Steps 1 st out) (reg : Reg)
    (notSi : reg ≠ .si) (notDi : reg ≠ .di) (notCx : reg ≠ .cx) : out.regs reg = st.regs reg := by
  let expected := FullCore.execute .repeCmpsb 2 st
  have first : FullCore.step st = some expected := FullCore.runtime_string_site loaded .internCompare entry
  have trace : FullCore.Steps 1 st expected := .succ first (.zero _)
  have same := ArchitectureCore.full_trace_exact trace run
  rw [same]
  exact skip_budget_compare_registers (st.regs .cx).toNat st reg notSi notDi notCx

private theorem skip_budget_jump_data_frame (st : State) (displacement : Word) :
    (RuntimeCore.execute false (.jumpRelative displacement) 2 st).regs = st.regs ∧
    (RuntimeCore.execute false (.jumpRelative displacement) 2 st).memory = st.memory ∧
    (RuntimeCore.execute false (.jumpRelative displacement) 2 st).segments = st.segments ∧
    (RuntimeCore.execute false (.jumpRelative displacement) 2 st).flags = st.flags :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- The same full actual REPE/JE/DEC/XOR/suffix-SCASB/JMP proof with a fixed
first-mismatch cursor supplied by matching input bytes and the first differing
byte. It makes the budget explicit across setup states representing the same
bytes, rather than selecting a different existential cursor for each state.
The surrounding candidate/search proof must derive these byte premises. -/
theorem intern_candidate_skip_fixed_execution {st : State} {symbol count matchedBytes : Nat}
    {candidateName : List Byte} (candidate : SymbolName st symbol candidateName)
    (destination : st.regs .di = BitVec.ofNat 16 symbol)
    (es : st.segments .es = st.segments .ds)
    (inside : matchedBytes < count) (cursorBound : matchedBytes ≤ candidateName.length)
    (lengthBound : count < 65536) (counter : st.regs .cx = BitVec.ofNat 16 count)
    (matching : CompareBytesEqual st matchedBytes)
    (different : st.memory (physical (st.segments .ds) (st.regs .si+BitVec.ofNat 16 matchedBytes)) ≠
      st.memory (physical (st.segments .es) (st.regs .di+BitVec.ofNat 16 matchedBytes)))
    (forward : st.flags.direction = false) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 207) (world : BiosWorld) :
    ∃ out : State, ArchitectureCore.Steps (5+2*(candidateName.length-matchedBytes+1)) st out ∧
      BiosExecution (5+2*(candidateName.length-matchedBytes+1)) st out world world [] ∧
      InternCandidateSkipPost st out (symbol+candidateName.length+1) ∧
      (∀ actual, ArchitectureCore.Steps (5+2*(candidateName.length-matchedBytes+1)) st actual →
        BiosExecution (5+2*(candidateName.length-matchedBytes+1)) st actual world world [] ∧
          InternCandidateSkipPost st actual (symbol+candidateName.length+1)) := by
  obtain ⟨compared,compareRun,compareBios,comparePost,compareAll⟩ :=
    intern_compare_mismatch_execution loaded entry inside lengthBound forward counter matching different world
  have restFromCompare : ∀ compared : State, ArchitectureCore.Steps 1 st compared →
      InternMismatchPost st compared matchedBytes (count) →
      ∃ out, ArchitectureCore.Steps (3+(2*(candidateName.length-matchedBytes+1)+1)) compared out ∧
        BiosExecution (3+(2*(candidateName.length-matchedBytes+1)+1)) compared out world world [] ∧
        InternCandidateSkipPost st out (symbol+candidateName.length+1) ∧
        (∀ actual, ArchitectureCore.Steps (3+(2*(candidateName.length-matchedBytes+1)+1)) compared actual →
          BiosExecution (3+(2*(candidateName.length-matchedBytes+1)+1)) compared actual world world [] ∧
            InternCandidateSkipPost st actual (symbol+candidateName.length+1)) := by
    intro compared compareTrace comparedPost
    have compareCode : RuntimeCodeLoaded compared := by
      unfold RuntimeCodeLoaded
      rw [comparedPost.memory,comparedPost.segments]
      exact loaded
    have restFromPrep : ∀ prepared : State, InternMismatchPrepPost compared prepared →
        ∃ out, ArchitectureCore.Steps (2*(candidateName.length-matchedBytes+1)+1) prepared out ∧
          BiosExecution (2*(candidateName.length-matchedBytes+1)+1) prepared out world world [] ∧
          InternCandidateSkipPost st out (symbol+candidateName.length+1) ∧
          (∀ actual, ArchitectureCore.Steps (2*(candidateName.length-matchedBytes+1)+1) prepared actual →
            BiosExecution (2*(candidateName.length-matchedBytes+1)+1) prepared actual world world [] ∧
              InternCandidateSkipPost st actual (symbol+candidateName.length+1)) := by
      intro prepared preparedPost
      have preparedMemory := preparedPost.memory.trans comparedPost.memory
      have preparedSegments := preparedPost.segments.trans comparedPost.segments
      have represented : SymbolName prepared symbol candidateName := by
        apply symbolName_frame candidate
        intro i bound
        rw [preparedMemory,preparedSegments]
      have preparedCode : RuntimeCodeLoaded prepared := by
        unfold RuntimeCodeLoaded
        rw [preparedMemory,preparedSegments]
        exact loaded
      have preparedEs : prepared.segments .es = prepared.segments .ds := by rw [preparedSegments]; exact es
      have preparedDestination : prepared.regs .di = BitVec.ofNat 16 (symbol+matchedBytes) := by
        rw [preparedPost.destination,comparedPost.destination,destination,BitVec.ofNat_add_ofNat]
        have bound : symbol+matchedBytes+1 < 65536 := by have nameBound := candidate.bound; omega
        simpa only [Nat.add_assoc] using skip_budget_word_decrement (symbol+matchedBytes) bound
      have preparedForward : prepared.flags.direction = false := preparedPost.direction.trans (comparedPost.direction.trans forward)
      have scan := intern_candidate_suffix_scan_execution represented cursorBound preparedDestination preparedEs
        preparedCode preparedPost.entry preparedForward preparedPost.accumulator world
      have finish : ∀ scanned : State, InternScanLoopPost prepared scanned (candidateName.length-matchedBytes) →
          scanned.regs .di = BitVec.ofNat 16 (symbol+candidateName.length+1) →
          InternCandidateSkipPost st (internCandidateJump scanned) (symbol+candidateName.length+1) := by
        intro scanned scannedPost nextDestination
        have scanCode : RuntimeCodeLoaded scanned := by
          unfold RuntimeCodeLoaded
          rw [scannedPost.memory,scannedPost.segments]
          exact preparedCode
        have jump := intern_candidate_jump_execution scanCode scannedPost.entry world
        have jumpFrame := skip_budget_jump_data_frame scanned (BitVec.ofNat 16 65514)
        refine ⟨jump.2.2.1,(congrFun jumpFrame.1 .di).trans nextDestination,?_,?_,
          jumpFrame.2.1.trans (scannedPost.memory.trans preparedMemory),
          jumpFrame.2.2.1.trans (scannedPost.segments.trans preparedSegments),
          (congrArg (fun flags => flags.direction) jumpFrame.2.2.2).trans
            (scannedPost.direction.trans (preparedPost.direction.trans comparedPost.direction)),?_,?_⟩
        · exact (congrFun jumpFrame.1 .ax).trans ((scannedPost.registers .ax (by decide)).trans preparedPost.ax)
        · intro reg notDi notAx notSi notCx
          exact (congrFun jumpFrame.1 reg).trans ((scannedPost.registers reg notDi).trans
            ((preparedPost.registers reg notDi notAx).trans
              (skip_budget_compare_actual_registers loaded entry compareTrace reg notSi notDi notCx)))
        · exact (congrArg (fun flags => flags.interrupt) jumpFrame.2.2.2).trans
            (scannedPost.interrupt.trans (preparedPost.interrupt.trans comparedPost.interrupt))
        · exact (congrArg (fun flags => flags.trap) jumpFrame.2.2.2).trans
            (scannedPost.trap.trans (preparedPost.trap.trans comparedPost.trap))
      obtain ⟨scanned,scanRun,scanBios,scanPost,nextDestination,scanAll⟩ := scan
      have scanCode : RuntimeCodeLoaded scanned := by
        unfold RuntimeCodeLoaded
        rw [scanPost.memory,scanPost.segments]
        exact preparedCode
      have jump := intern_candidate_jump_execution scanCode scanPost.entry world
      refine ⟨internCandidateJump scanned,skip_budget_append scanRun jump.1,?_,finish scanned scanPost nextDestination,?_⟩
      · simpa using bios_execution_append scanBios jump.2.1
      · intro actual observed
        obtain ⟨actualScanned,observedScan,observedJump⟩ :=
          skip_budget_split (n := 2*(candidateName.length-matchedBytes+1)) (m := 1) observed
        obtain ⟨actualScanBios,actualScanPost,actualDestination⟩ := scanAll actualScanned observedScan
        have actualScanCode : RuntimeCodeLoaded actualScanned := by
          unfold RuntimeCodeLoaded
          rw [actualScanPost.memory,actualScanPost.segments]
          exact preparedCode
        have actualJump := intern_candidate_jump_execution actualScanCode actualScanPost.entry world
        have same := actualJump.2.2.2 actual observedJump
        rw [same]
        exact ⟨by simpa using bios_execution_append actualScanBios actualJump.2.1,
          finish actualScanned actualScanPost actualDestination⟩
    obtain ⟨prepared,prepRun,prepBios,prepPost,prepAll⟩ :=
      intern_mismatch_prep_execution compareCode comparedPost.entry comparedPost.different world
    obtain ⟨out,restRun,restBios,post,restAll⟩ := restFromPrep prepared prepPost
    refine ⟨out,skip_budget_append prepRun restRun,?_,post,?_⟩
    · simpa using bios_execution_append prepBios restBios
    · intro actual observed
      obtain ⟨actualPrepared,observedPrep,observedRest⟩ :=
        skip_budget_split (n := 3) (m := 2*(candidateName.length-matchedBytes+1)+1) observed
      obtain ⟨actualPrepBios,actualPrepPost⟩ := prepAll actualPrepared observedPrep
      obtain ⟨_,_,_,_,actualRestAll⟩ := restFromPrep actualPrepared actualPrepPost
      obtain ⟨actualRestBios,actualPost⟩ := actualRestAll actual observedRest
      exact ⟨by simpa using bios_execution_append actualPrepBios actualRestBios,actualPost⟩
  obtain ⟨out,restRun,restBios,post,restAll⟩ := restFromCompare compared compareRun comparePost
  have cost : 5+2*(candidateName.length-matchedBytes+1) = 1+(3+(2*(candidateName.length-matchedBytes+1)+1)) := by omega
  refine ⟨out,?_,?_,post,?_⟩
  · rw [cost]
    exact skip_budget_append compareRun restRun
  · rw [cost]
    simpa using bios_execution_append compareBios restBios
  · intro actual observed
    rw [cost] at observed
    obtain ⟨actualCompared,observedCompare,observedRest⟩ :=
      skip_budget_split (n := 1) (m := 3+(2*(candidateName.length-matchedBytes+1)+1)) observed
    obtain ⟨actualCompareBios,actualComparePost⟩ := compareAll actualCompared observedCompare
    obtain ⟨_,_,_,_,actualRestAll⟩ := restFromCompare actualCompared observedCompare actualComparePost
    obtain ⟨actualRestBios,actualPost⟩ := actualRestAll actual observedRest
    constructor
    · rw [cost]
      simpa using bios_execution_append actualCompareBios actualRestBios
    · exact actualPost

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_candidate_skip_fixed_execution
