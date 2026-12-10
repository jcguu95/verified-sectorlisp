import SectorLisp.X86.InternTokenCompare

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem matching_compare_registers (count : Nat) (st : State) (reg : Reg)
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

def internMatchTail1 (st : State) := execute (.branch .equal (BitVec.ofNat 16 10)) 2 st
def internMatchTail2 (st : State) := execute (.pop .cx) 1 (internMatchTail1 st)
def internMatchTail3 (st : State) := execute .ret 1 (internMatchTail2 st)

macro "intern_match_tail_simp" : tactic => `(tactic|
  simp_all [internMatchTail1,internMatchTail2,internMatchTail3,SectorLisp.X86.execute,
    conditionHolds,loadWord,setReg,setIp,BitVec.add_assoc,
    show (4 : Word)=2+2 from by decide])

structure InternMatchTailPost (before out : State) : Prop where
  returned : out.ip = loadWord before .ss (before.regs .sp+2)
  restored : out.regs .cx = loadWord before .ss (before.regs .sp)
  stack : out.regs .sp = before.regs .sp+4
  registers : ∀ reg, reg ≠ .cx → reg ≠ .sp → out.regs reg = before.regs reg
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  flags : out.flags = before.flags

/-- The real JE209 taken to221, POP CX221 and RET222 consume exactly the
saved token pointer and caller return word. This tail writes no memory and
does not assume a desired return address or restored count. -/
theorem intern_match_tail_execution {st : State} (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 209) (equal : st.flags.zero = true) :
    FullCore.Steps 3 st (internMatchTail3 st) ∧ InternMatchTailPost st (internMatchTail3 st) := by
  have branchIp : (internMatchTail1 st).ip = 221 := by
    simp [internMatchTail1,SectorLisp.X86.execute,conditionHolds,equal,setIp,entry]
  have popIp : (internMatchTail2 st).ip = 222 := by
    change (internMatchTail1 st).ip+1=222
    rw [branchIp]
    rfl
  have branchMemory : (internMatchTail1 st).memory = st.memory := by intern_match_tail_simp
  have branchSegments : (internMatchTail1 st).segments = st.segments := by intern_match_tail_simp
  have popMemory : (internMatchTail2 st).memory = st.memory := by intern_match_tail_simp
  have popSegments : (internMatchTail2 st).segments = st.segments := by intern_match_tail_simp
  have branchCode : RuntimeCodeLoaded (internMatchTail1 st) := by
    unfold RuntimeCodeLoaded
    rw [branchMemory,branchSegments]
    exact loaded
  have popCode : RuntimeCodeLoaded (internMatchTail2 st) := by
    unfold RuntimeCodeLoaded
    rw [popMemory,popSegments]
    exact loaded
  have branch : FullCore.step st = some (internMatchTail1 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.branch .equal (BitVec.ofNat 16 10)))
      (length := 2) loaded 209 2 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have pop : FullCore.step (internMatchTail1 st) = some (internMatchTail2 st) := by
    apply FullCore.runtime_step_window (instruction := .core (.pop .cx))
      (length := 1) branchCode 221 1 branchIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have ret : FullCore.step (internMatchTail2 st) = some (internMatchTail3 st) := by
    apply FullCore.runtime_step_window (instruction := .core .ret)
      (length := 1) popCode 222 1 popIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have post : InternMatchTailPost st (internMatchTail3 st) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intern_match_tail_simp
    · intern_match_tail_simp
    · intern_match_tail_simp
    · intro reg notCx notSp
      intern_match_tail_simp
    · intern_match_tail_simp
    · intern_match_tail_simp
    · intern_match_tail_simp
  exact ⟨.succ branch (.succ pop (.succ ret (.zero _))),post⟩

structure InternMatchedReturnPost (before out : State) (scratch symbol count : Nat) : Prop where
  result : out.regs .ax = BitVec.ofNat 16 symbol
  restored : out.regs .cx = BitVec.ofNat 16 scratch
  returned : out.ip = loadWord before .ss (before.regs .sp+2)
  stack : out.regs .sp = before.regs .sp+4
  source : out.regs .si = before.regs .si+BitVec.ofNat 16 count
  destination : out.regs .di = before.regs .di+BitVec.ofNat 16 count
  registers : ∀ reg, reg ≠ .cx → reg ≠ .sp → reg ≠ .si → reg ≠ .di → out.regs reg = before.regs reg
  memory : out.memory = before.memory
  segments : out.segments = before.segments
  direction : out.flags.direction = before.flags.direction
  interrupt : out.flags.interrupt = before.flags.interrupt
  trap : out.flags.trap = before.flags.trap

/-- Equal represented spellings cause the real Intern matching return path:
REPE207, JE209, POP221 and RET222. AX returns the candidate's actual offset,
CX restores the saved token/heap-frontier word, and SP consumes both saved
words. Every admitted full four-instruction trace has the same post and empty
BIOS events. Candidate setup and ordered first-match search remain separate;
the candidate AX word and saved scratch word must be derived there. -/
theorem intern_matching_name_return_execution {st : State} {scratch symbol : Nat} {name : List Byte}
    (token : ScratchTokenRep st scratch name) (candidate : SymbolName st symbol name)
    (source : st.regs .si = BitVec.ofNat 16 scratch)
    (destination : st.regs .di = BitVec.ofNat 16 symbol)
    (candidateWord : st.regs .ax = BitVec.ofNat 16 symbol)
    (savedScratch : loadWord st .ss (st.regs .sp) = BitVec.ofNat 16 scratch)
    (es : st.segments .es = st.segments .ds)
    (counter : st.regs .cx = BitVec.ofNat 16 (name.length+1))
    (forward : st.flags.direction = false) (loaded : RuntimeCodeLoaded st)
    (entry : st.ip = 207) (world : BiosWorld) :
    ∃ out, ArchitectureCore.Steps 4 st out ∧ BiosExecution 4 st out world world [] ∧
      InternMatchedReturnPost st out scratch symbol (name.length+1) ∧
      (∀ actual, ArchitectureCore.Steps 4 st actual →
        BiosExecution 4 st actual world world [] ∧ InternMatchedReturnPost st actual scratch symbol (name.length+1)) := by
  let compared := FullCore.execute .repeCmpsb 2 st
  have first : FullCore.step st = some compared := FullCore.runtime_string_site loaded .internCompare entry
  have firstTrace : FullCore.Steps 1 st compared := .succ first (.zero _)
  have comparedPost : InternComparePost st compared (name.length+1) := by
    obtain ⟨out,run,bios,post,all⟩ := intern_token_compare_execution token candidate source destination es counter forward loaded entry world
    have same := ArchitectureCore.full_trace_exact firstTrace run
    rw [same] at post
    exact post
  have comparedRegisters : ∀ reg, reg ≠ .si → reg ≠ .di → reg ≠ .cx → compared.regs reg = st.regs reg := by
    intro reg notSi notDi notCx
    exact matching_compare_registers (st.regs .cx).toNat st reg notSi notDi notCx
  have comparedSp := comparedRegisters .sp (by decide) (by decide) (by decide)
  have comparedCode : RuntimeCodeLoaded compared := by
    unfold RuntimeCodeLoaded
    rw [comparedPost.memory,comparedPost.segments]
    exact loaded
  have comparedWords : ∀ offset, loadWord compared .ss offset = loadWord st .ss offset := by
    intro offset
    unfold loadWord
    rw [comparedPost.memory,comparedPost.segments]
  obtain ⟨tailTrace,tailPost⟩ := intern_match_tail_execution comparedCode comparedPost.entry comparedPost.equal
  have post : InternMatchedReturnPost st (internMatchTail3 compared) scratch symbol (name.length+1) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,tailPost.memory.trans comparedPost.memory,
      tailPost.segments.trans comparedPost.segments,?_,?_,?_⟩
    · exact (tailPost.registers .ax (by decide) (by decide)).trans
        ((comparedRegisters .ax (by decide) (by decide) (by decide)).trans candidateWord)
    · rw [tailPost.restored,comparedSp,comparedWords]
      exact savedScratch
    · rw [tailPost.returned,comparedSp,comparedWords]
    · rw [tailPost.stack,comparedSp]
    · exact (tailPost.registers .si (by decide) (by decide)).trans comparedPost.source
    · exact (tailPost.registers .di (by decide) (by decide)).trans comparedPost.destination
    · intro reg notCx notSp notSi notDi
      exact (tailPost.registers reg notCx notSp).trans (comparedRegisters reg notSi notDi notCx)
    · exact (congrArg (fun flags => flags.direction) tailPost.flags).trans comparedPost.direction
    · exact (congrArg (fun flags => flags.interrupt) tailPost.flags).trans comparedPost.interrupt
    · exact (congrArg (fun flags => flags.trap) tailPost.flags).trans comparedPost.trap
  have fullTrace : FullCore.Steps 4 st (internMatchTail3 compared) := .succ first tailTrace
  have cpuTrace := RuntimeCore.base_steps_lift (LogicCore.base_steps_lift fullTrace)
  refine ⟨internMatchTail3 compared,ArchitectureCore.base_steps_lift cpuTrace,
    bios_execution_base_steps cpuTrace world,post,?_⟩
  intro actual observed
  have same := ArchitectureCore.full_trace_exact fullTrace observed
  rw [same]
  exact ⟨bios_execution_base_steps cpuTrace world,post⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.intern_match_tail_execution
#print axioms SectorLisp.X86.intern_matching_name_return_execution
