import SectorLisp.X86.BiosExecution

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- Re-storing the actual two bytes just read leaves all memory unchanged,
including at physical bus wrap. This does not assume a desired stored word. -/
theorem write16_read_back (memory : Memory) (address : Address) :
    write16 memory address (read16 memory address) = memory := by
  funext point
  have distinct := address_next_ne address
  have lowBound := (memory address).isLt
  have highBound := (memory (address+1)).isLt
  by_cases first : point = address
  · subst point
    apply BitVec.eq_of_toNat_eq
    simp [write16,storeByte,read16,distinct]
    omega
  · by_cases second : point = address+1
    · subst point
      apply BitVec.eq_of_toNat_eq
      simp [write16,storeByte,read16]
      omega
    · exact write16_frame first second

private theorem candidate_reload_stack_cancel (word : Word) : word+2-2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

def internCandidateReload1 (st : State) := execute (.pop .si) 1 st
def internCandidateReload2 (st : State) := execute (.push (.reg .si)) 1 (internCandidateReload1 st)

structure InternCandidateReloadPost (before out : State) : Prop where
  entry : out.ip = 199
  source : out.regs .si = loadWord before .ss (before.regs .sp)
  stack : out.regs .sp = before.regs .sp
  registers : ∀ reg, reg ≠ .si → out.regs reg = before.regs reg
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  flags : out.flags = before.flags

/-- Actual candidate-loop POP SI197/PUSH SI198 restores its own saved token
pointer, SP and every memory byte. The intermediate POP does not change memory;
the real PUSH is proved to re-store exactly the bytes just loaded. All admitted
two-step traces meet this post and leave the BIOS world unchanged. The later
MOV/MOV/CMP/JE and whole ordered Intern search remain separate obligations. -/
theorem intern_candidate_reload_execution {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 197) (world : BiosWorld) :
    ∃ out, ArchitectureCore.Steps 2 st out ∧ BiosExecution 2 st out world world [] ∧
      RuntimeCodeLoaded out ∧ InternCandidateReloadPost st out ∧
      (∀ actual, ArchitectureCore.Steps 2 st actual →
        BiosExecution 2 st actual world world [] ∧ RuntimeCodeLoaded actual ∧ InternCandidateReloadPost st actual) := by
  have firstIp : (internCandidateReload1 st).ip = 198 := by
    change st.ip+1=198
    rw [entry]
    rfl
  have finalIp : (internCandidateReload2 st).ip = 199 := by
    change (internCandidateReload1 st).ip+1=199
    rw [firstIp]
    rfl
  have memory : (internCandidateReload2 st).memory = st.memory := by
    change write16 st.memory (physical (st.segments .ss) (st.regs .sp+2-2))
      (loadWord st .ss (st.regs .sp)) = st.memory
    rw [candidate_reload_stack_cancel]
    exact write16_read_back st.memory (physical (st.segments .ss) (st.regs .sp))
  have stack : (internCandidateReload2 st).regs .sp = st.regs .sp := by
    change st.regs .sp+2-2=st.regs .sp
    exact candidate_reload_stack_cancel _
  have segments : (internCandidateReload2 st).segments = st.segments := rfl
  have post : InternCandidateReloadPost st (internCandidateReload2 st) := by
    refine ⟨finalIp,rfl,stack,?_,memory,segments,rfl⟩
    intro reg notSi
    by_cases isSp : reg = .sp
    · subst reg
      exact stack
    · simp [internCandidateReload1,internCandidateReload2,SectorLisp.X86.execute,
        readOperand,storeWord,setMemory,setReg,setIp,notSi,isSp]
  have firstCode : RuntimeCodeLoaded (internCandidateReload1 st) := loaded
  have finalCode : RuntimeCodeLoaded (internCandidateReload2 st) := by
    unfold RuntimeCodeLoaded
    rw [memory,segments]
    exact loaded
  have first : FullCore.step st = some (internCandidateReload1 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.pop .si))
      (length := 1) loaded 197 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (internCandidateReload1 st) = some (internCandidateReload2 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .si)))
      (length := 1) firstCode 198 1 firstIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have trace : FullCore.Steps 2 st (internCandidateReload2 st) := .succ first (.succ second (.zero _))
  have cpuTrace := RuntimeCore.base_steps_lift (LogicCore.base_steps_lift trace)
  refine ⟨internCandidateReload2 st,ArchitectureCore.base_steps_lift cpuTrace,
    bios_execution_base_steps cpuTrace world,finalCode,post,?_⟩
  intro actual observed
  have same := ArchitectureCore.full_trace_exact trace observed
  rw [same]
  exact ⟨bios_execution_base_steps cpuTrace world,finalCode,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.write16_read_back
#print axioms SectorLisp.X86.intern_candidate_reload_execution
