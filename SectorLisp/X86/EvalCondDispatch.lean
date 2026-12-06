import SectorLisp.X86.EvalCellHeader

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem cond_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

private theorem cond_split {n m : Nat} {st out : State}
    (actual : ArchitectureCore.Steps (n+m) st out) :
    ∃ middle, ArchitectureCore.Steps n st middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing st with
  | zero => exact ⟨st,.zero _,by simpa using actual⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) st out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using actual
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,sourcePrefix,suffix⟩ := ih tail
      exact ⟨middle,.succ first sourcePrefix,suffix⟩

def evalCond1 (st : State) := RuntimeCore.execute false (evalCellSiteInstruction .quoteBranch) 2 st
def evalCond2 (st : State) := RuntimeCore.execute false (evalCellSiteInstruction .condCompare) 3 (evalCond1 st)
def evalCond3 (st : State) := RuntimeCore.execute false (evalCellSiteInstruction .condBranch) 2 (evalCond2 st)
def evalCondRun (auxiliary : Bool) (st : State) := evalCond3 (evalCell4 (evalCellDispatch auxiliary st))

private theorem cond_set_ip_frame (st : State) (nextIp : Word) : EvalReadOnly st (setIp st nextIp) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem cond_first_frame (st : State) : EvalReadOnly st (evalCond1 st) := by
  unfold evalCond1
  simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute]
  split <;> exact cond_set_ip_frame st _

/-- Both branches and the immediate CMP retain every register and memory
byte. Only CMP's defined status flags change. -/
theorem eval_cond_tail_frame (st : State) : EvalReadOnly st (evalCond3 st) := by
  have first := cond_first_frame st
  have compare : EvalReadOnly (evalCond1 st) (evalCond2 st) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have last : EvalReadOnly (evalCond2 st) (evalCond3 st) := by
    unfold evalCond3
    simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute]
    split <;> exact cond_set_ip_frame (evalCond2 st) _
  exact ⟨last.memory.trans (compare.memory.trans first.memory),
    last.segments.trans (compare.segments.trans first.segments),
    last.registers.trans (compare.registers.trans first.registers),
    last.direction.trans (compare.direction.trans first.direction),
    last.interrupt.trans (compare.interrupt.trans first.interrupt),
    last.trap.trans (compare.trap.trans first.trap)⟩

private theorem eval_cond_ips {st : State} (entry : st.ip = 422) (notQuote : st.flags.zero = false)
    (operatorWord : st.regs .ax = BitVec.ofNat 16 18) :
    (evalCond1 st).ip = 424 ∧ (evalCond2 st).ip = 427 ∧ (evalCond3 st).ip = 390 := by
  have firstIp : (evalCond1 st).ip = 424 := by
    unfold evalCond1
    simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,conditionHolds,notQuote,setIp]
    rw [entry]
    simp [setIp]
  have secondIp : (evalCond2 st).ip = 427 := by
    simp only [evalCond2,evalCellSiteInstruction,RuntimeCore.execute,setIp]
    rw [firstIp]
    decide
  have zero : (evalCond2 st).flags.zero = true := by
    change (((evalCond1 st).regs .ax-BitVec.ofNat 16 18) == 0) = true
    have ax : (evalCond1 st).regs .ax = st.regs .ax := by
      unfold evalCond1
      simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
        SectorLisp.X86.execute]
      split <;> rfl
    rw [ax,operatorWord]
    decide
  refine ⟨firstIp,secondIp,?_⟩
  unfold evalCond3
  simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,conditionHolds,zero,setIp]
  rw [secondIp]
  simp [setIp]

/-- JE422 is untaken, CMP424 compares with18, and JE427 really targets
Evcon390. All actual three-step suffixes have the same output. -/
theorem eval_cond_tail_execution {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 422)
    (notQuote : st.flags.zero = false) (operatorWord : st.regs .ax = BitVec.ofNat 16 18) :
    ArchitectureCore.Steps 3 st (evalCond3 st) ∧ (evalCond3 st).ip = 390 ∧
    RuntimeCodeLoaded (evalCond3 st) ∧
    (∀ actual, ArchitectureCore.Steps 3 st actual → actual = evalCond3 st) := by
  have firstMemory : (evalCond1 st).memory = st.memory := (cond_first_frame st).memory
  have firstSegments : (evalCond1 st).segments = st.segments := (cond_first_frame st).segments
  have firstCode : RuntimeCodeLoaded (evalCond1 st) := by
    intro i bound
    simpa [firstMemory,firstSegments] using loaded i bound
  have secondCode : RuntimeCodeLoaded (evalCond2 st) := firstCode
  have frame := eval_cond_tail_frame st
  have finalCode : RuntimeCodeLoaded (evalCond3 st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using loaded i bound
  have ips := eval_cond_ips entry notQuote operatorWord
  have lift : ∀ {before : State}, RuntimeCodeLoaded before → ∀ site : EvalCellSite,
      before.ip = BitVec.ofNat 16 (evalCellSiteOffset site) → ArchitectureCore.Step before
        (RuntimeCore.execute false (evalCellSiteInstruction site) (evalCellSiteLength site) before) := by
    intro before code site ip
    exact ArchitectureCore.base_step_lift ⟨false,eval_cell_site_step code site ip false⟩
  refine ⟨.succ (lift loaded .quoteBranch entry)
    (.succ (lift firstCode .condCompare ips.1)
      (.succ (lift secondCode .condBranch ips.2.1) (.zero _))),ips.2.2,finalCode,?_⟩
  intro actual observed
  cases observed with
  | succ first tail =>
    have sameFirst := eval_cell_site_exact loaded .quoteBranch entry first
    cases sameFirst
    cases tail with
    | succ second tail =>
      have sameSecond := eval_cell_site_exact firstCode .condCompare ips.1 second
      cases sameSecond
      cases tail with
      | succ third final =>
        cases final
        exact eval_cell_site_exact secondCode .condBranch ips.2.1 third

structure EvalCondEntryPost (semantic : AssemblyLisp.EvalState) (before out : State) (clauses : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = 390
  clausesWord : out.regs .di = encodePtr clauses
  clausesBound : PtrInHeap semantic.data.next clauses
  frame : EvalCellFrame before out

/-- The complete ten-step COND dispatch preserves the original heap and
transfers the represented clauses pointer to Evcon, without an extra GC. -/
theorem eval_cond_dispatch_execution {semantic : AssemblyLisp.EvalState} {st : State} {address : Nat} {clauses : Ptr}
    (rep : EvalMemoryRep semantic st)
    (cell : AssemblyLisp.fetch semantic (.cell address) = some (.atom 18,clauses))
    (expressionWord : st.regs .ax = encodePtr (.cell address)) (forward : st.flags.direction = false)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409) (auxiliary : Bool) :
    ArchitectureCore.Steps 10 st (evalCondRun auxiliary st) ∧
    EvalCondEntryPost semantic st (evalCondRun auxiliary st) clauses ∧
    (∀ actual, ArchitectureCore.Steps 3 (evalCell4 (evalCellDispatch auxiliary st)) actual →
      EvalCondEntryPost semantic st actual clauses) := by
  have high := eval_cell_word_high rep.heap cell expressionWord
  have dispatch := eval_cell_dispatch_steps loaded entry high auxiliary
  have sourceRep := eval_readonly_memory rep dispatch.2.2
  have sourceCode : RuntimeCodeLoaded (evalCellDispatch auxiliary st) := by
    intro i bound
    simpa [dispatch.2.2.memory,dispatch.2.2.segments] using loaded i bound
  have sourceWord := (congrFun dispatch.2.2.registers .ax).trans expressionWord
  have header := eval_cell_header_execution sourceRep cell sourceWord (dispatch.2.2.direction.trans forward)
    sourceCode dispatch.2.1
  have words := assembly_fetch_words sourceRep cell
  have operatorWord : loadWord (evalCellDispatch auxiliary st) .ds
      ((evalCellDispatch auxiliary st).regs .ax) = BitVec.ofNat 16 18 := by
    rw [sourceWord]
    exact words.2.1
  have notQuote : (evalCell4 (evalCellDispatch auxiliary st)).flags.zero = false := by
    change ((loadWord (evalCellDispatch auxiliary st) .ds
      ((evalCellDispatch auxiliary st).regs .ax)-BitVec.ofNat 16 12) == 0) = false
    rw [operatorWord]
    decide
  have suffix := eval_cond_tail_execution header.2.1.code header.2.1.entry notQuote header.2.1.functionWord
  have finalFrame := eval_cond_tail_frame (evalCell4 (evalCellDispatch auxiliary st))
  have wholeFrame : EvalCellFrame st (evalCondRun auxiliary st) := by
    refine ⟨finalFrame.memory.trans (header.2.1.frame.memory.trans dispatch.2.2.memory),
      finalFrame.segments.trans (header.2.1.frame.segments.trans dispatch.2.2.segments),?_,
      finalFrame.direction.trans (header.2.1.frame.direction.trans dispatch.2.2.direction),
      finalFrame.interrupt.trans (header.2.1.frame.interrupt.trans dispatch.2.2.interrupt),
      finalFrame.trap.trans (header.2.1.frame.trap.trans dispatch.2.2.trap)⟩
    intro reg apartAx apartSi apartDi
    exact (congrFun finalFrame.registers reg).trans
      ((header.2.1.frame.registers reg apartAx apartSi apartDi).trans (congrFun dispatch.2.2.registers reg))
  have post : EvalCondEntryPost semantic st (evalCondRun auxiliary st) clauses :=
    ⟨eval_readonly_memory header.2.1.representation finalFrame,suffix.2.2.1,suffix.2.1,
      (congrFun finalFrame.registers .di).trans header.2.1.argumentWord,header.2.1.argumentBound,wholeFrame⟩
  refine ⟨cond_append dispatch.1 (cond_append header.1 suffix.1),post,?_⟩
  intro actual observed
  rw [suffix.2.2.2 actual observed]
  exact post

/-- Every observed full dispatch reaches the typed Evcon entry contract;
the TEST AF is extracted from its actual prefix. -/
theorem eval_cond_dispatch_actual {semantic : AssemblyLisp.EvalState} {st out : State} {address : Nat} {clauses : Ptr}
    (rep : EvalMemoryRep semantic st)
    (cell : AssemblyLisp.fetch semantic (.cell address) = some (.atom 18,clauses))
    (expressionWord : st.regs .ax = encodePtr (.cell address)) (forward : st.flags.direction = false)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409) (actual : ArchitectureCore.Steps 10 st out) :
    EvalCondEntryPost semantic st out clauses := by
  have high := eval_cell_word_high rep.heap cell expressionWord
  obtain ⟨middle,first,suffix⟩ := cond_split (n := 3) (m := 7) actual
  obtain ⟨auxiliary,equal,dispatchIp⟩ := eval_cell_dispatch_actual loaded entry high first
  subst middle
  have dispatch := eval_cell_dispatch_steps loaded entry high auxiliary
  have sourceCode : RuntimeCodeLoaded (evalCellDispatch auxiliary st) := by
    intro i bound
    simpa [dispatch.2.2.memory,dispatch.2.2.segments] using loaded i bound
  obtain ⟨headerState,headerTrace,tailTrace⟩ := cond_split (n := 4) (m := 3) suffix
  have same := eval_cell_header_actual sourceCode dispatchIp headerTrace
  subst headerState
  exact (eval_cond_dispatch_execution rep cell expressionWord forward loaded entry auxiliary).2.2 out tailTrace

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_cond_tail_frame
#print axioms SectorLisp.X86.eval_cond_tail_execution
#print axioms SectorLisp.X86.eval_cond_dispatch_execution
#print axioms SectorLisp.X86.eval_cond_dispatch_actual
