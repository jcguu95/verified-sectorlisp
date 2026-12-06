import SectorLisp.X86.InternCompare

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem mismatch_word_succ (base : Word) (i : Nat) :
    base+BitVec.ofNat 16 (i+1) = (base+1)+BitVec.ofNat 16 i := by
  have offset : BitVec.ofNat 16 (i+1) = BitVec.ofNat 16 1+BitVec.ofNat 16 i := by
    rw [BitVec.ofNat_add_ofNat]
    congr 1
    omega
  rw [offset]
  change base+((1 : Word)+BitVec.ofNat 16 i) = _
  rw [BitVec.add_assoc]

private theorem mismatch_counter {st : State} {count : Nat}
    (bounded : count+1 < 65536) (counter : st.regs .cx = BitVec.ofNat 16 (count+1)) :
    st.regs .cx-1 = BitVec.ofNat 16 count := by
  have cxNat : (st.regs .cx).toNat = count+1 := by
    rw [counter]
    simp only [BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  change (st.regs .cx-BitVec.ofNat 16 1).toNat = (BitVec.ofNat 16 count).toNat
  have decrement : (st.regs .cx-BitVec.ofNat 16 1).toNat = (st.regs .cx).toNat-1 :=
    word_decrement_toNat (st.regs .cx) 1 (by rw [cxNat]; omega)
  rw [decrement,cxNat]
  simp only [BitVec.toNat_ofNat]
  omega

/-- Matching matchedLength bytes and the actual first differing pair determine
REPE's stop. The differing comparison is executed and consumes one count;
neither a desired ZF nor a machine output is an input assumption. -/
theorem repe_cmpsb_mismatch_loop (matchedLength count : Nat) (st : State)
    (inside : matchedLength < count) (bounded : count < 65536)
    (forward : st.flags.direction = false)
    (counter : st.regs .cx = BitVec.ofNat 16 count)
    (matching : CompareBytesEqual st matchedLength)
    (different : st.memory (physical (st.segments .ds) (st.regs .si+BitVec.ofNat 16 matchedLength)) ≠
      st.memory (physical (st.segments .es) (st.regs .di+BitVec.ofNat 16 matchedLength))) :
    (repeCmpsbLoop count st).regs .cx = BitVec.ofNat 16 (count-(matchedLength+1)) ∧
    (repeCmpsbLoop count st).regs .si = st.regs .si+BitVec.ofNat 16 (matchedLength+1) ∧
    (repeCmpsbLoop count st).regs .di = st.regs .di+BitVec.ofNat 16 (matchedLength+1) ∧
    (repeCmpsbLoop count st).flags.zero = false := by
  induction matchedLength generalizing count st with
  | zero =>
    cases count with
    | zero => omega
    | succ count =>
      let compared := setReg (cmpsbData st) .cx (st.regs .cx-1)
      have firstDifferent : st.memory (physical (st.segments .ds) (st.regs .si)) ≠
          st.memory (physical (st.segments .es) (st.regs .di)) := by simpa using different
      have firstFalse : compared.flags.zero = false := by
        cases flag : compared.flags.zero with
        | false => rfl
        | true => exact False.elim (firstDifferent ((cmpsbData_zero st).mp flag))
      have action : repeCmpsbLoop (count+1) st = compared := by
        change (if compared.flags.zero then repeCmpsbLoop count compared else compared) = _
        simp [firstFalse]
      rw [action]
      refine ⟨?_,?_,?_,firstFalse⟩
      · change st.regs .cx-1 = BitVec.ofNat 16 (count+1-(0+1))
        simpa using mismatch_counter bounded counter
      · simp [compared,cmpsbData,stringDelta,forward,setReg,setFlags]
      · simp [compared,cmpsbData,stringDelta,forward,setReg,setFlags]
  | succ matchedLength ih =>
    cases count with
    | zero => omega
    | succ count =>
      let compared := setReg (cmpsbData st) .cx (st.regs .cx-1)
      have firstEqual : st.memory (physical (st.segments .ds) (st.regs .si)) =
          st.memory (physical (st.segments .es) (st.regs .di)) := by
        simpa [CompareBytesEqual] using matching 0 (by omega)
      have firstTrue : compared.flags.zero = true := (cmpsbData_zero st).mpr firstEqual
      have nextCounter : compared.regs .cx = BitVec.ofNat 16 count := mismatch_counter bounded counter
      have nextForward : compared.flags.direction = false := forward
      have nextSi : compared.regs .si = st.regs .si+1 := by
        simp [compared,cmpsbData,stringDelta,forward,setReg,setFlags]
      have nextDi : compared.regs .di = st.regs .di+1 := by
        simp [compared,cmpsbData,stringDelta,forward,setReg,setFlags]
      have nextMatching : CompareBytesEqual compared matchedLength := by
        intro i bound
        change st.memory (physical (st.segments .ds) (compared.regs .si+BitVec.ofNat 16 i)) =
          st.memory (physical (st.segments .es) (compared.regs .di+BitVec.ofNat 16 i))
        rw [nextSi,nextDi,← mismatch_word_succ,← mismatch_word_succ]
        exact matching (i+1) (by omega)
      have nextDifferent : compared.memory
          (physical (compared.segments .ds) (compared.regs .si+BitVec.ofNat 16 matchedLength)) ≠
          compared.memory (physical (compared.segments .es) (compared.regs .di+BitVec.ofNat 16 matchedLength)) := by
        change st.memory (physical (st.segments .ds) (compared.regs .si+BitVec.ofNat 16 matchedLength)) ≠
          st.memory (physical (st.segments .es) (compared.regs .di+BitVec.ofNat 16 matchedLength))
        rw [nextSi,nextDi,← mismatch_word_succ,← mismatch_word_succ]
        exact different
      have rest := ih count compared (by omega) (by omega) nextForward nextCounter nextMatching nextDifferent
      have action : repeCmpsbLoop (count+1) st = repeCmpsbLoop count compared := by
        change (if compared.flags.zero then repeCmpsbLoop count compared else compared) = _
        rw [if_pos firstTrue]
      rw [action]
      refine ⟨?_,?_,?_,rest.2.2.2⟩
      · rw [rest.1]
        congr 1
        omega
      · rw [rest.2.1,nextSi,← mismatch_word_succ]
      · rw [rest.2.2.1,nextDi,← mismatch_word_succ]

structure InternMismatchPost (before out : State) (matchedLength count : Nat) : Prop where
  entry : out.ip = 209
  remaining : out.regs .cx = BitVec.ofNat 16 (count-(matchedLength+1))
  source : out.regs .si = before.regs .si+BitVec.ofNat 16 (matchedLength+1)
  destination : out.regs .di = before.regs .di+BitVec.ofNat 16 (matchedLength+1)
  different : out.flags.zero = false
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

/-- The real fixed REPE207 instruction stops just after the first differing
byte. Its actual indices/count and false JE condition hold for every admitted
one-instruction trace, with no BIOS events. The following JE/DEC/XOR, suffix
NUL scan and ordered first-match Intern loop still require composition. -/
theorem intern_compare_mismatch_execution {st : State} {matchedLength count : Nat}
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 207)
    (inside : matchedLength < count) (bounded : count < 65536)
    (forward : st.flags.direction = false) (counter : st.regs .cx = BitVec.ofNat 16 count)
    (matching : CompareBytesEqual st matchedLength)
    (different : st.memory (physical (st.segments .ds) (st.regs .si+BitVec.ofNat 16 matchedLength)) ≠
      st.memory (physical (st.segments .es) (st.regs .di+BitVec.ofNat 16 matchedLength))) (world : BiosWorld) :
    ∃ out : State, ArchitectureCore.Steps 1 st out ∧ BiosExecution 1 st out world world [] ∧
      InternMismatchPost st out matchedLength count ∧
      (∀ actual, ArchitectureCore.Steps 1 st actual →
        BiosExecution 1 st actual world world [] ∧ InternMismatchPost st actual matchedLength count) := by
  have cxNat : (st.regs .cx).toNat = count := by
    rw [counter]
    simp only [BitVec.toNat_ofNat]
    omega
  have data := repe_cmpsb_mismatch_loop matchedLength count st inside bounded forward counter matching different
  have frame := repeCmpsbLoop_frame count st
  let out := FullCore.execute .repeCmpsb 2 st
  have output : out = setIp (repeCmpsbLoop count st) (st.ip+BitVec.ofNat 16 2) := by
    simp only [out,FullCore.execute,repeCmpsbData,cxNat]
  have post : InternMismatchPost st out matchedLength count := by
    rw [output]
    refine ⟨?_,data.1,data.2.1,data.2.2.1,?_,frame.1,frame.2.1,
      frame.2.2.2.1,frame.2.2.2.2.1,frame.2.2.2.2.2⟩
    · change st.ip+BitVec.ofNat 16 2=209
      rw [entry]
      rfl
    · simpa [setIp] using data.2.2.2
  have instruction : FullCore.step st = some out := FullCore.runtime_string_site loaded .internCompare entry
  have fullTrace : FullCore.Steps 1 st out := .succ instruction (.zero _)
  have cpuTrace := RuntimeCore.base_steps_lift (LogicCore.base_steps_lift fullTrace)
  refine ⟨out,ArchitectureCore.base_steps_lift cpuTrace,bios_execution_base_steps cpuTrace world,post,?_⟩
  intro actual observed
  have same := ArchitectureCore.full_trace_exact fullTrace observed
  rw [same]
  exact ⟨bios_execution_base_steps cpuTrace world,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.repe_cmpsb_mismatch_loop
#print axioms SectorLisp.X86.intern_compare_mismatch_execution
