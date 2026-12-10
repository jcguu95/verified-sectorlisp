import SectorLisp.X86.GetTokenLoopDispatch
import SectorLisp.X86.GetTokenPrefix

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def getTokenLoopKeyboard (auxiliary : Bool) (st : State) :=
  RuntimeCore.execute auxiliary (getTokenSiteInstruction .zero) 2 (getTokenLoopSkip st)

structure GetTokenLoopKeyboardPost (before out : State) : Prop where
  entry : out.ip=98
  function : out.regs .ax=0
  memory : out.memory=before.memory
  segments : out.segments=before.segments
  registers : ∀ reg, reg ≠ .ax → out.regs reg=before.regs reg
  direction : out.flags.direction=before.flags.direction
  interrupt : out.flags.interrupt=before.flags.interrupt
  trap : out.flags.trap=before.flags.trap

private theorem token_loop_space_split {n m : Nat} {st out : State}
    (actual : ArchitectureCore.Steps (n+m) st out) :
    ∃ middle, ArchitectureCore.Steps n st middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing st with
  | zero => exact ⟨st,.zero _,by simpa using actual⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) st out := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using actual
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,front,back⟩ := ih tail
      exact ⟨middle,.succ first front,back⟩

/-- Actual whitespace repeat88→98 has four instructions and no RAM writes.
DI, SI and every non-AX register stay unchanged. Both real XOR AF choices
retain the accumulated prefix and complete represented heap/cache. -/
theorem get_token_loop_space_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {scratch : Nat} {token : List Byte} (rep : EvalMemoryRep semantic st) (prefixRep : TokenPrefixRep st scratch token)
    (code : RuntimeCodeLoaded st) (entry : st.ip=88) (space : (readByteReg st .dl).toNat≤32)
    (auxiliary : Bool) (world : BiosWorld) :
    ArchitectureCore.Steps 4 st (getTokenLoopKeyboard auxiliary st) ∧
      BiosExecution 4 st (getTokenLoopKeyboard auxiliary st) world world [] ∧
      RuntimeCodeLoaded (getTokenLoopKeyboard auxiliary st) ∧ EvalMemoryRep semantic (getTokenLoopKeyboard auxiliary st) ∧
      TokenPrefixRep (getTokenLoopKeyboard auxiliary st) scratch token ∧ GetTokenLoopKeyboardPost st (getTokenLoopKeyboard auxiliary st) ∧
      (∀ actual, ArchitectureCore.Steps 4 st actual → ∃ choice, actual=getTokenLoopKeyboard choice st ∧
        BiosExecution 4 st actual world world [] ∧ RuntimeCodeLoaded actual ∧ EvalMemoryRep semantic actual ∧
        TokenPrefixRep actual scratch token ∧ GetTokenLoopKeyboardPost st actual) := by
  have dispatch := get_token_loop_dispatch_execution code entry world
  have frame := dispatch.2.2.2.1
  have middleIp : (getTokenLoopSkip st).ip=96 := by simpa only [if_pos space] using frame.entry
  have outPost : ∀ choice, GetTokenLoopKeyboardPost st (getTokenLoopKeyboard choice st) := by
    intro choice
    refine ⟨?_,?_,frame.memory,frame.segments,?_,frame.direction,frame.interrupt,frame.trap⟩
    · change (getTokenLoopSkip st).ip+2=98
      rw [middleIp]
      rfl
    · simp [getTokenLoopKeyboard,getTokenSiteInstruction,RuntimeCore.execute,LogicCore.execute,wordXorData,setReg,setFlags,setIp]
    · intro reg apart
      simp only [getTokenLoopKeyboard,getTokenSiteInstruction,RuntimeCore.execute,LogicCore.execute,wordXorData,
        setReg,setFlags,setIp,if_neg apart]
      exact frame.registers reg apart
  have represented : ∀ choice, EvalMemoryRep semantic (getTokenLoopKeyboard choice st) ∧
      TokenPrefixRep (getTokenLoopKeyboard choice st) scratch token ∧ RuntimeCodeLoaded (getTokenLoopKeyboard choice st) := by
    intro choice
    have post := outPost choice
    refine ⟨?_,?_,?_⟩
    · refine ⟨?_,?_,(post.registers .bp (by decide)).trans rep.cache⟩
      · refine ⟨(congrFun post.segments .ds).trans rep.heap.ds,rep.heap.capacity,
          (post.registers .cx (by decide)).trans rep.heap.frontier,rep.heap.domain,rep.heap.children,?_⟩
        intro address car cdr defined
        simpa only [MachineCell,loadWord,post.memory,post.segments] using rep.heap.encoded address car cdr defined
      · intro symbol car cdr defined
        simpa only [MachineCell,loadWord,post.memory,post.segments] using rep.atomic symbol car cdr defined
    · refine ⟨prefixRep.bound,prefixRep.nonzero,?_⟩
      intro i inside
      simpa only [post.memory,post.segments] using prefixRep.bytes i inside
    · intro i inside
      rw [post.memory,post.segments]
      exact code i inside
  have run : ∀ choice, BiosExecution 4 st (getTokenLoopKeyboard choice st) world world [] := by
    intro choice
    have zero : RuntimeCore.Steps 1 (getTokenLoopSkip st) (getTokenLoopKeyboard choice st) :=
      .succ ⟨choice,get_token_site_step dispatch.2.2.1 .zero middleIp choice⟩ (.zero _)
    simpa only [List.nil_append] using bios_execution_append dispatch.2.1 (bios_execution_base_steps zero world)
  refine ⟨bios_execution_steps (run auxiliary),run auxiliary,(represented auxiliary).2.2,(represented auxiliary).1,
    (represented auxiliary).2.1,outPost auxiliary,?_⟩
  intro actual observed
  obtain ⟨middle,front,back⟩ := token_loop_space_split (n := 3) (m := 1) observed
  have same := (dispatch.2.2.2.2 middle front).1
  cases same
  cases back with
  | succ zero final =>
    obtain ⟨choice,same⟩ := get_token_site_actual dispatch.2.2.1 .zero middleIp zero
    cases final
    refine ⟨choice,same,?_,?_,?_,?_,?_⟩
    all_goals rw [same]
    · exact run choice
    · exact (represented choice).2.2
    · exact (represented choice).1
    · exact (represented choice).2.1
    · exact outPost choice

end SectorLisp.X86

#print axioms SectorLisp.X86.get_token_loop_space_execution
