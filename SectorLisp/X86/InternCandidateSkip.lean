import SectorLisp.X86.InternTokenMismatch
import SectorLisp.X86.InternMismatchPrelude
import SectorLisp.X86.InternScanSuffix

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem candidate_skip_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ArchitectureCore.Steps.succ instruction (ih second)

private theorem candidate_skip_split {n m : Nat} {before out : State}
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

private theorem candidate_word_decrement (offset : Nat) (bound : offset+1 < 65536) :
    BitVec.ofNat 16 (offset+1)-1 = BitVec.ofNat 16 offset := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 16 (offset+1)-BitVec.ofNat 16 1).toNat = (BitVec.ofNat 16 offset).toNat
  have decrement : (BitVec.ofNat 16 (offset+1)-BitVec.ofNat 16 1).toNat =
      (BitVec.ofNat 16 (offset+1)).toNat-1 :=
    word_decrement_toNat (BitVec.ofNat 16 (offset+1)) 1 (by simp only [BitVec.toNat_ofNat]; omega)
  rw [decrement]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem candidate_compare_registers (count : Nat) (st : State) (reg : Reg)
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

private theorem candidate_compare_actual_registers {st out : State}
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 207)
    (run : ArchitectureCore.Steps 1 st out) (reg : Reg)
    (notSi : reg ≠ .si) (notDi : reg ≠ .di) (notCx : reg ≠ .cx) : out.regs reg = st.regs reg := by
  let expected := FullCore.execute .repeCmpsb 2 st
  have first : FullCore.step st = some expected := FullCore.runtime_string_site loaded .internCompare entry
  have trace : FullCore.Steps 1 st expected := .succ first (.zero _)
  have same := ArchitectureCore.full_trace_exact trace run
  rw [same]
  exact candidate_compare_registers (st.regs .cx).toNat st reg notSi notDi notCx

def internCandidateJump (st : State) :=
  RuntimeCore.execute false (.jumpRelative (BitVec.ofNat 16 65514)) 2 st

private theorem candidate_jump_data_frame (st : State) (displacement : Word) :
    (RuntimeCore.execute false (.jumpRelative displacement) 2 st).regs = st.regs ∧
    (RuntimeCore.execute false (.jumpRelative displacement) 2 st).memory = st.memory ∧
    (RuntimeCore.execute false (.jumpRelative displacement) 2 st).segments = st.segments ∧
    (RuntimeCore.execute false (.jumpRelative displacement) 2 st).flags = st.flags :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- The actual short JMP217 returns to the candidate loop at197, preserving
the entire data state. Every admitted architectural step is the same jump. -/
theorem intern_candidate_jump_execution {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 217) (world : BiosWorld) :
    ArchitectureCore.Steps 1 st (internCandidateJump st) ∧
      BiosExecution 1 st (internCandidateJump st) world world [] ∧
      (internCandidateJump st).ip = 197 ∧
      (∀ actual, ArchitectureCore.Steps 1 st actual → actual = internCandidateJump st) := by
  have instruction : ∀ auxiliary, RuntimeCore.stepWithAuxiliary auxiliary st = some (internCandidateJump st) := by
    intro auxiliary
    apply RuntimeCore.runtime_step_window (instruction := .jumpRelative (BitVec.ofNat 16 65514))
      (length := 2) loaded 217 2 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have trace : RuntimeCore.Steps 1 st (internCandidateJump st) := .succ ⟨false,instruction false⟩ (.zero _)
  have target : (internCandidateJump st).ip = 197 := by
    change st.ip+BitVec.ofNat 16 2+BitVec.ofNat 16 65514=197
    rw [entry]
    rfl
  refine ⟨ArchitectureCore.base_steps_lift trace,bios_execution_base_steps trace world,target,?_⟩
  intro actual observed
  have decoded : RuntimeCore.decode (fetch st) = some (.jumpRelative (BitVec.ofNat 16 65514),2) := by
    have consumed := fetch_runtime_prefix loaded 217 2 entry (by decide) (by decide)
    have window : RuntimeCore.decode ((List.range 2).map (fun i => binaryByte (217+i)) ++ (fetch st).drop 2) =
        some (.jumpRelative (BitVec.ofNat 16 65514),2) := by
      cases suffix : (fetch st).drop 2 <;> rfl
    rw [← consumed,List.take_append_drop] at window
    exact window
  cases observed with
  | succ first tail =>
    obtain ⟨auxiliary,transition⟩ := ArchitectureCore.base_step_restrict decoded first
    cases tail
    exact Option.some.inj (transition.symm.trans (instruction auxiliary))

structure InternCandidateSkipPost (before out : State) (nextOffset : Nat) : Prop where
  entry : out.ip = 197
  destination : out.regs .di = BitVec.ofNat 16 nextOffset
  ax : out.regs .ax = 0
  registers : ∀ reg, reg ≠ .di → reg ≠ .ax → reg ≠ .si → reg ≠ .cx → out.regs reg = before.regs reg
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

/-- One whole rejected candidate, from represented different spellings at
REPE207 through JE/DEC/XOR, the remaining candidate-name NUL scan and JMP217
back to197. The first-difference cursor is derived from bytes, not assumed.
The common full budget and result hold for every admitted XOR AF trace; caller
registers, symbol/token bytes and BIOS world are preserved. This does not yet
prove the candidate setup, successful return, new-name copy or whole Intern. -/
theorem intern_candidate_skip_execution {st : State} {scratch symbol : Nat}
    {tokenName candidateName : List Byte}
    (token : ScratchTokenRep st scratch tokenName) (candidate : SymbolName st symbol candidateName)
    (source : st.regs .si = BitVec.ofNat 16 scratch)
    (destination : st.regs .di = BitVec.ofNat 16 symbol)
    (es : st.segments .es = st.segments .ds) (namesDifferent : tokenName ≠ candidateName)
    (lengthBound : tokenName.length+1 < 65536)
    (counter : st.regs .cx = BitVec.ofNat 16 (tokenName.length+1))
    (forward : st.flags.direction = false) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 207) (world : BiosWorld) :
    ∃ (matchedBytes : Nat) (out : State), matchedBytes < tokenName.length+1 ∧ matchedBytes ≤ candidateName.length ∧
      ArchitectureCore.Steps (5+2*(candidateName.length-matchedBytes+1)) st out ∧
      BiosExecution (5+2*(candidateName.length-matchedBytes+1)) st out world world [] ∧
      InternCandidateSkipPost st out (symbol+candidateName.length+1) ∧
      (∀ actual, ArchitectureCore.Steps (5+2*(candidateName.length-matchedBytes+1)) st actual →
        BiosExecution (5+2*(candidateName.length-matchedBytes+1)) st actual world world [] ∧
          InternCandidateSkipPost st actual (symbol+candidateName.length+1)) := by
  obtain ⟨matchedBytes,compared,prefixBound,cursorBound,compareRun,compareBios,comparePost,compareAll⟩ :=
    intern_token_mismatch_execution token candidate source destination es namesDifferent lengthBound counter forward loaded entry world
  have restFromCompare : ∀ compared : State, ArchitectureCore.Steps 1 st compared →
      InternMismatchPost st compared matchedBytes (tokenName.length+1) →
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
        simpa only [Nat.add_assoc] using candidate_word_decrement (symbol+matchedBytes) bound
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
        have jumpFrame := candidate_jump_data_frame scanned (BitVec.ofNat 16 65514)
        refine ⟨jump.2.2.1,(congrFun jumpFrame.1 .di).trans nextDestination,?_,?_,
          jumpFrame.2.1.trans (scannedPost.memory.trans preparedMemory),
          jumpFrame.2.2.1.trans (scannedPost.segments.trans preparedSegments),
          (congrArg (fun flags => flags.direction) jumpFrame.2.2.2).trans
            (scannedPost.direction.trans (preparedPost.direction.trans comparedPost.direction)),?_,?_⟩
        · exact (congrFun jumpFrame.1 .ax).trans ((scannedPost.registers .ax (by decide)).trans preparedPost.ax)
        · intro reg notDi notAx notSi notCx
          exact (congrFun jumpFrame.1 reg).trans ((scannedPost.registers reg notDi).trans
            ((preparedPost.registers reg notDi notAx).trans
              (candidate_compare_actual_registers loaded entry compareTrace reg notSi notDi notCx)))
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
      refine ⟨internCandidateJump scanned,candidate_skip_append scanRun jump.1,?_,finish scanned scanPost nextDestination,?_⟩
      · simpa using bios_execution_append scanBios jump.2.1
      · intro actual observed
        obtain ⟨actualScanned,observedScan,observedJump⟩ :=
          candidate_skip_split (n := 2*(candidateName.length-matchedBytes+1)) (m := 1) observed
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
    refine ⟨out,candidate_skip_append prepRun restRun,?_,post,?_⟩
    · simpa using bios_execution_append prepBios restBios
    · intro actual observed
      obtain ⟨actualPrepared,observedPrep,observedRest⟩ :=
        candidate_skip_split (n := 3) (m := 2*(candidateName.length-matchedBytes+1)+1) observed
      obtain ⟨actualPrepBios,actualPrepPost⟩ := prepAll actualPrepared observedPrep
      obtain ⟨_,_,_,_,actualRestAll⟩ := restFromPrep actualPrepared actualPrepPost
      obtain ⟨actualRestBios,actualPost⟩ := actualRestAll actual observedRest
      exact ⟨by simpa using bios_execution_append actualPrepBios actualRestBios,actualPost⟩
  obtain ⟨out,restRun,restBios,post,restAll⟩ := restFromCompare compared compareRun comparePost
  have cost : 5+2*(candidateName.length-matchedBytes+1) = 1+(3+(2*(candidateName.length-matchedBytes+1)+1)) := by omega
  refine ⟨matchedBytes,out,prefixBound,cursorBound,?_,?_,post,?_⟩
  · rw [cost]
    exact candidate_skip_append compareRun restRun
  · rw [cost]
    simpa using bios_execution_append compareBios restBios
  · intro actual observed
    rw [cost] at observed
    obtain ⟨actualCompared,observedCompare,observedRest⟩ :=
      candidate_skip_split (n := 1) (m := 3+(2*(candidateName.length-matchedBytes+1)+1)) observed
    obtain ⟨actualCompareBios,actualComparePost⟩ := compareAll actualCompared observedCompare
    obtain ⟨_,_,_,_,actualRestAll⟩ := restFromCompare actualCompared observedCompare actualComparePost
    obtain ⟨actualRestBios,actualPost⟩ := actualRestAll actual observedRest
    constructor
    · rw [cost]
      simpa using bios_execution_append actualCompareBios actualRestBios
    · exact actualPost

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_candidate_jump_execution
#print axioms SectorLisp.X86.intern_candidate_skip_execution
