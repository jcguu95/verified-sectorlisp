import SectorLisp.X86.GcStack
import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem compare_word_succ (base : Word) (i : Nat) :
    base+BitVec.ofNat 16 (i+1) = (base+1)+BitVec.ofNat 16 i := by
  have offset : BitVec.ofNat 16 (i+1) = BitVec.ofNat 16 1+BitVec.ofNat 16 i := by
    rw [BitVec.ofNat_add_ofNat]
    congr 1
    omega
  rw [offset]
  change base+((1 : Word)+BitVec.ofNat 16 i) = _
  rw [BitVec.add_assoc]

/-- An actual byte comparison prefix, expressed in the CPU's own memory and
segment addresses. It does not assert flags, a machine output, or a first-match
symbol-table result. Count includes the NUL when comparing complete names. -/
def CompareBytesEqual (st : State) (count : Nat) : Prop :=
  ∀ i, i < count →
    st.memory (physical (st.segments .ds) (st.regs .si+BitVec.ofNat 16 i)) =
    st.memory (physical (st.segments .es) (st.regs .di+BitVec.ofNat 16 i))

/-- Matching input bytes derive REPE's full comparison, remaining count,
advanced indices and final ZF. Incoming ZF is irrelevant when count is nonzero;
zero repetitions preserve it. The actual action still compares each byte. -/
theorem repe_cmpsb_matching_loop (count : Nat) (st : State)
    (bounded : count < 65536) (forward : st.flags.direction = false)
    (counter : st.regs .cx = BitVec.ofNat 16 count)
    (matching : CompareBytesEqual st count) :
    (repeCmpsbLoop count st).regs .cx = 0 ∧
    (repeCmpsbLoop count st).regs .si = st.regs .si+BitVec.ofNat 16 count ∧
    (repeCmpsbLoop count st).regs .di = st.regs .di+BitVec.ofNat 16 count ∧
    (repeCmpsbLoop count st).flags.zero = if count=0 then st.flags.zero else true := by
  induction count generalizing st with
  | zero =>
    refine ⟨?_,?_,?_,rfl⟩
    · change st.regs .cx = 0
      exact counter
    · change st.regs .si = st.regs .si+BitVec.ofNat 16 0
      simp
    · change st.regs .di = st.regs .di+BitVec.ofNat 16 0
      simp
  | succ count ih =>
    let compared := setReg (cmpsbData st) .cx (st.regs .cx-1)
    have firstEqual : st.memory (physical (st.segments .ds) (st.regs .si)) =
        st.memory (physical (st.segments .es) (st.regs .di)) := by
      simpa [CompareBytesEqual] using matching 0 (by omega)
    have firstZero : compared.flags.zero = true := (cmpsbData_zero st).mpr firstEqual
    have nextForward : compared.flags.direction = false := forward
    have cxNat : (st.regs .cx).toNat = count+1 := by
      rw [counter]
      simp only [BitVec.toNat_ofNat]
      omega
    have nextCounter : compared.regs .cx = BitVec.ofNat 16 count := by
      change st.regs .cx-1 = BitVec.ofNat 16 count
      apply BitVec.eq_of_toNat_eq
      change (st.regs .cx-BitVec.ofNat 16 1).toNat = (BitVec.ofNat 16 count).toNat
      have decrement := word_decrement_toNat (st.regs .cx) 1 (by rw [cxNat]; omega)
      rw [decrement,cxNat]
      simp only [BitVec.toNat_ofNat]
      omega
    have nextSi : compared.regs .si = st.regs .si+1 := by
      simp [compared,cmpsbData,stringDelta,forward,setReg,setFlags]
    have nextDi : compared.regs .di = st.regs .di+1 := by
      simp [compared,cmpsbData,stringDelta,forward,setReg,setFlags]
    have nextMatching : CompareBytesEqual compared count := by
      intro i inside
      change st.memory (physical (st.segments .ds) (compared.regs .si+BitVec.ofNat 16 i)) =
        st.memory (physical (st.segments .es) (compared.regs .di+BitVec.ofNat 16 i))
      rw [nextSi,nextDi,← compare_word_succ,← compare_word_succ]
      exact matching (i+1) (by omega)
    have rest := ih compared (by omega) nextForward nextCounter nextMatching
    have action : repeCmpsbLoop (count+1) st = repeCmpsbLoop count compared := by
      change (if compared.flags.zero then repeCmpsbLoop count compared else compared) = _
      rw [if_pos firstZero]
    rw [action]
    refine ⟨rest.1,?_,?_,?_⟩
    · rw [rest.2.1,nextSi,← compare_word_succ]
    · rw [rest.2.2.1,nextDi,← compare_word_succ]
    · rw [rest.2.2.2,firstZero]
      simp

structure InternComparePost (before out : State) (count : Nat) : Prop where
  entry : out.ip = 209
  exhausted : out.regs .cx = 0
  source : out.regs .si = before.regs .si+BitVec.ofNat 16 count
  destination : out.regs .di = before.regs .di+BitVec.ofNat 16 count
  equal : out.flags.zero = true
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

/-- Matching bytes give the real fixed Intern REPE instruction at207 and its
derived JE condition at209. Every admitted one-instruction execution has that
post and an empty-event world trace. This proves neither the preceding search
nor the whole Intern/READ procedure; table layout and first match remain open. -/
theorem intern_compare_matching_execution {st : State} {count : Nat}
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 207)
    (positive : 0 < count) (bounded : count < 65536)
    (forward : st.flags.direction = false) (counter : st.regs .cx = BitVec.ofNat 16 count)
    (matching : CompareBytesEqual st count) (world : BiosWorld) :
    ∃ out : State, ArchitectureCore.Steps 1 st out ∧
      BiosExecution 1 st out world world [] ∧ InternComparePost st out count ∧
      (∀ actual, ArchitectureCore.Steps 1 st actual →
        BiosExecution 1 st actual world world [] ∧ InternComparePost st actual count) := by
  have cxNat : (st.regs .cx).toNat = count := by
    rw [counter]
    simp only [BitVec.toNat_ofNat]
    omega
  have data := repe_cmpsb_matching_loop count st bounded forward counter matching
  have frame := repeCmpsbLoop_frame count st
  let out := FullCore.execute .repeCmpsb 2 st
  have output : out = setIp (repeCmpsbLoop count st) (st.ip+BitVec.ofNat 16 2) := by
    simp only [out,FullCore.execute,repeCmpsbData,cxNat]
  have post : InternComparePost st out count := by
    rw [output]
    refine ⟨?_,data.1,data.2.1,data.2.2.1,?_,frame.1,frame.2.1,
      frame.2.2.2.1,frame.2.2.2.2.1,frame.2.2.2.2.2⟩
    · change st.ip+BitVec.ofNat 16 2=209
      rw [entry]
      rfl
    · simpa [setIp,Nat.ne_of_gt positive] using data.2.2.2
  have instruction : FullCore.step st = some out := FullCore.runtime_string_site loaded .internCompare entry
  have fullTrace : FullCore.Steps 1 st out := .succ instruction (.zero _)
  have cpuTrace := RuntimeCore.base_steps_lift (LogicCore.base_steps_lift fullTrace)
  refine ⟨out,ArchitectureCore.base_steps_lift cpuTrace,bios_execution_base_steps cpuTrace world,post,?_⟩
  intro actual observed
  have same := ArchitectureCore.full_trace_exact fullTrace observed
  rw [same]
  exact ⟨bios_execution_base_steps cpuTrace world,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.repe_cmpsb_matching_loop
#print axioms SectorLisp.X86.intern_compare_matching_execution
