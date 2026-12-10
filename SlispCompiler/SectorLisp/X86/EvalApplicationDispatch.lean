import SectorLisp.X86.EvalCondDispatch

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem application_dispatch_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

private theorem application_dispatch_split {n m : Nat} {st out : State}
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

/-- A zero comparison result cannot hide a different bounded word. -/
theorem eval_subtract_beq_zero_false {word constant : Word} (different : word ≠ constant) :
    ((word-constant) == 0) = false := by
  cases flag : ((word-constant) == 0) with
  | false => rfl
  | true =>
    have zero : word-constant=0 := beq_iff_eq.mp flag
    have number := congrArg BitVec.toNat zero
    have wordBound := word.isLt
    have constantBound := constant.isLt
    simp only [BitVec.toNat_sub,show (0 : Word).toNat=0 from by decide] at number
    have equal : word=constant := BitVec.eq_of_toNat_eq (by omega)
    exact False.elim (different equal)

private theorem application_dispatch_ips {st : State} (entry : st.ip = 422) (notQuote : st.flags.zero = false)
    (notCond : st.regs .ax ≠ BitVec.ofNat 16 18) :
    (evalCond1 st).ip = 424 ∧ (evalCond2 st).ip = 427 ∧ (evalCond3 st).ip = 429 := by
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
  have zero : (evalCond2 st).flags.zero = false := by
    change (((evalCond1 st).regs .ax-BitVec.ofNat 16 18) == 0) = false
    have ax : (evalCond1 st).regs .ax = st.regs .ax := by
      unfold evalCond1
      simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute]
      split <;> rfl
    rw [ax]
    exact eval_subtract_beq_zero_false notCond
  refine ⟨firstIp,secondIp,?_⟩
  unfold evalCond3
  simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
    SectorLisp.X86.execute,conditionHolds,zero,setIp]
  rw [secondIp]
  simp [setIp]

/-- JE422 is untaken, CMP424 compares with18, and JE427 falls through
to general application429. All actual three-step suffixes have the same output. -/
theorem eval_application_branch_tail_execution {st : State} (loaded : RuntimeCodeLoaded st) (entry : st.ip = 422)
    (notQuote : st.flags.zero = false) (notCond : st.regs .ax ≠ BitVec.ofNat 16 18) :
    ArchitectureCore.Steps 3 st (evalCond3 st) ∧ (evalCond3 st).ip = 429 ∧
    RuntimeCodeLoaded (evalCond3 st) ∧
    (∀ actual, ArchitectureCore.Steps 3 st actual → actual = evalCond3 st) := by
  have genericFrame : ∀ target : Word, EvalReadOnly st (setIp st target) := by
    intro target
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have firstFrame : EvalReadOnly st (evalCond1 st) := by
    unfold evalCond1
    simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute]
    split <;> exact genericFrame _
  have firstMemory := firstFrame.memory
  have firstSegments := firstFrame.segments
  have firstCode : RuntimeCodeLoaded (evalCond1 st) := by
    intro i bound
    simpa [firstMemory,firstSegments] using loaded i bound
  have secondCode : RuntimeCodeLoaded (evalCond2 st) := firstCode
  have frame := eval_cond_tail_frame st
  have finalCode : RuntimeCodeLoaded (evalCond3 st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using loaded i bound
  have ips := application_dispatch_ips entry notQuote notCond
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

structure EvalApplicationEntryPost (semantic : AssemblyLisp.EvalState) (before out : State) (function arguments : Ptr) : Prop where
  representation : EvalMemoryRep semantic out
  code : RuntimeCodeLoaded out
  entry : out.ip = 429
  functionWord : out.regs .ax = encodePtr function
  functionBound : PtrInHeap semantic.data.next function
  argumentWord : out.regs .di = encodePtr arguments
  argumentBound : PtrInHeap semantic.data.next arguments
  frame : EvalCellFrame before out

/-- The complete ten-step general application dispatch derives both untaken
branches from actual bounded function identity. Its output is the real429 entry;
no recursive Evlis/Apply/GC result is assumed. -/
theorem eval_application_dispatch_execution {semantic : AssemblyLisp.EvalState} {st : State} {address : Nat}
    {function arguments : Ptr} (rep : EvalMemoryRep semantic st)
    (cell : AssemblyLisp.fetch semantic (.cell address) = some (function,arguments))
    (notQuote : function ≠ .atom 12) (notCond : function ≠ .atom 18)
    (expressionWord : st.regs .ax = encodePtr (.cell address)) (forward : st.flags.direction = false)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409) (auxiliary : Bool) :
    ArchitectureCore.Steps 10 st (evalCondRun auxiliary st) ∧
    EvalApplicationEntryPost semantic st (evalCondRun auxiliary st) function arguments ∧
    (∀ actual, ArchitectureCore.Steps 3 (evalCell4 (evalCellDispatch auxiliary st)) actual →
      EvalApplicationEntryPost semantic st actual function arguments) := by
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
  have notQuoteWord : encodePtr function ≠ BitVec.ofNat 16 12 := by
    intro equal
    apply notQuote
    apply encodePtr_injective rep.heap.capacity header.2.1.functionBound (show PtrInHeap semantic.data.next (.atom 12) from by change 12<32768; decide)
    simpa only [encodePtr] using equal
  have notCondWord : encodePtr function ≠ BitVec.ofNat 16 18 := by
    intro equal
    apply notCond
    apply encodePtr_injective rep.heap.capacity header.2.1.functionBound (show PtrInHeap semantic.data.next (.atom 18) from by change 18<32768; decide)
    simpa only [encodePtr] using equal
  have quoteFlag : (evalCell4 (evalCellDispatch auxiliary st)).flags.zero = false := by
    change ((loadWord (evalCellDispatch auxiliary st) .ds ((evalCellDispatch auxiliary st).regs .ax)-BitVec.ofNat 16 12) == 0) = false
    rw [sourceWord,words.2.1]
    exact eval_subtract_beq_zero_false notQuoteWord
  have condWord : (evalCell4 (evalCellDispatch auxiliary st)).regs .ax ≠ BitVec.ofNat 16 18 := by
    rw [header.2.1.functionWord]
    exact notCondWord
  have suffix := eval_application_branch_tail_execution header.2.1.code header.2.1.entry quoteFlag condWord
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
  have post : EvalApplicationEntryPost semantic st (evalCondRun auxiliary st) function arguments :=
    ⟨eval_readonly_memory header.2.1.representation finalFrame,suffix.2.2.1,suffix.2.1,
      (congrFun finalFrame.registers .ax).trans header.2.1.functionWord,header.2.1.functionBound,
      (congrFun finalFrame.registers .di).trans header.2.1.argumentWord,header.2.1.argumentBound,wholeFrame⟩
  refine ⟨application_dispatch_append dispatch.1 (application_dispatch_append header.1 suffix.1),post,?_⟩
  intro actual observed
  rw [suffix.2.2.2 actual observed]
  exact post

/-- Every observed full dispatch reaches the typed application entry contract;
the TEST AF is extracted from its actual prefix. -/
theorem eval_application_dispatch_actual {semantic : AssemblyLisp.EvalState} {st out : State} {address : Nat} {function arguments : Ptr}
    (rep : EvalMemoryRep semantic st)
    (cell : AssemblyLisp.fetch semantic (.cell address) = some (function,arguments))
    (notQuote : function ≠ .atom 12) (notCond : function ≠ .atom 18)
    (expressionWord : st.regs .ax = encodePtr (.cell address)) (forward : st.flags.direction = false)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409) (actual : ArchitectureCore.Steps 10 st out) :
    EvalApplicationEntryPost semantic st out function arguments := by
  have high := eval_cell_word_high rep.heap cell expressionWord
  obtain ⟨middle,first,suffix⟩ := application_dispatch_split (n := 3) (m := 7) actual
  obtain ⟨auxiliary,equal,dispatchIp⟩ := eval_cell_dispatch_actual loaded entry high first
  subst middle
  have dispatch := eval_cell_dispatch_steps loaded entry high auxiliary
  have sourceCode : RuntimeCodeLoaded (evalCellDispatch auxiliary st) := by
    intro i bound
    simpa [dispatch.2.2.memory,dispatch.2.2.segments] using loaded i bound
  obtain ⟨headerState,headerTrace,tailTrace⟩ := application_dispatch_split (n := 4) (m := 3) suffix
  have same := eval_cell_header_actual sourceCode dispatchIp headerTrace
  subst headerState
  exact (eval_application_dispatch_execution rep cell notQuote notCond expressionWord forward loaded entry auxiliary).2.2 out tailTrace

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_subtract_beq_zero_false
#print axioms SectorLisp.X86.eval_application_branch_tail_execution
#print axioms SectorLisp.X86.eval_application_dispatch_execution
#print axioms SectorLisp.X86.eval_application_dispatch_actual
