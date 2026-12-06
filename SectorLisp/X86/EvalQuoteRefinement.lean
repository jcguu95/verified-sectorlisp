import SectorLisp.X86.EvalQuoteTail

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

private theorem quote_append {n m : Nat} {st middle out : State}
    (first : ArchitectureCore.Steps n st middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) st out := by
  induction first with
  | zero st => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ArchitectureCore.Steps.succ instruction (ih second)

private theorem quote_split {n m : Nat} {st out : State}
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

def evalQuoteRun (auxiliary : Bool) (st : State) :=
  evalQuoteTail (evalCell4 (evalCellDispatch auxiliary st))

/-- QUOTE uses all ten actual instructions: TEST/JZ/JNS, XCHG/LODSW/CMP/MOV,
JE, CAR's MOV and RET. Every TEST AF choice is allowed; all later bytes and
branch facts follow from the original source representation. -/
theorem eval_quote_execution {semantic : AssemblyLisp.EvalState} {st : State}
    {address : Nat} {arguments value rest : Ptr} (rep : EvalMemoryRep semantic st)
    (expressionCell : AssemblyLisp.fetch semantic (.cell address) = some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic arguments = some (value,rest))
    (expressionWord : st.regs .ax = encodePtr (.cell address)) (forward : st.flags.direction = false)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409) (auxiliary : Bool) :
    ArchitectureCore.Steps 10 st (evalQuoteRun auxiliary st) ∧
    AssocPost st (evalQuoteRun auxiliary st) semantic.data.heap semantic.data.next value ∧
    EvalMemoryRep semantic (evalQuoteRun auxiliary st) ∧
    (∀ actual, ArchitectureCore.Steps 3 (evalCell4 (evalCellDispatch auxiliary st)) actual →
      AssocPost st actual semantic.data.heap semantic.data.next value ∧ EvalMemoryRep semantic actual) := by
  have high := eval_cell_word_high rep.heap expressionCell expressionWord
  have dispatch := eval_cell_dispatch_steps loaded entry high auxiliary
  have frame := dispatch.2.2
  have sourceRep := eval_readonly_memory rep frame
  have sourceCode : RuntimeCodeLoaded (evalCellDispatch auxiliary st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using loaded i bound
  have sourceWord := (congrFun frame.registers .ax).trans expressionWord
  have header := eval_cell_header_execution sourceRep expressionCell sourceWord
    (frame.direction.trans forward) sourceCode dispatch.2.1
  have words := assembly_fetch_words sourceRep expressionCell
  have operatorWord : loadWord (evalCellDispatch auxiliary st) .ds
      ((evalCellDispatch auxiliary st).regs .ax) = BitVec.ofNat 16 12 := by
    rw [sourceWord]
    exact words.2.1
  have zero := eval_cell_quote_zero operatorWord
  have tail := eval_quote_tail_execution header.2.1.representation argumentCell
    header.2.1.argumentWord header.2.1.code header.2.1.entry zero
  have transport : ∀ actual, AssocPost (evalCell4 (evalCellDispatch auxiliary st)) actual
      semantic.data.heap semantic.data.next value →
      AssocPost st actual semantic.data.heap semantic.data.next value := by
    intro actual post
    exact assoc_post_transport (eval_readonly_assoc_frame frame)
      (eval_quote_header_post_transport header.2.1.frame post)
  refine ⟨quote_append dispatch.1 (quote_append header.1 tail.1),
    transport _ tail.2.1,tail.2.2.1,?_⟩
  intro actual observed
  have post := tail.2.2.2 actual observed
  exact ⟨transport actual post.1,post.2⟩

/-- Every observed ten-step run realizes the original assembly Lisp QUOTE
rule. The selected TEST AF may differ from the witness run, and the full actual
return/frame post and evaluator representation hold for every such trace. -/
theorem eval_quote_actual_refines {effects : AssemblyLisp.PrimitiveEffects}
    {semantic : AssemblyLisp.EvalState} {st out : State} {address : Nat} {arguments value rest environment : Ptr}
    (rep : EvalMemoryRep semantic st)
    (expressionCell : AssemblyLisp.fetch semantic (.cell address) = some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic arguments = some (value,rest))
    (expressionWord : st.regs .ax = encodePtr (.cell address)) (forward : st.flags.direction = false)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409) (actual : ArchitectureCore.Steps 10 st out) :
    AssocPost st out semantic.data.heap semantic.data.next value ∧ EvalMemoryRep semantic out ∧
    AssemblyLisp.Eval effects semantic (.cell address) environment semantic value [] := by
  have high := eval_cell_word_high rep.heap expressionCell expressionWord
  obtain ⟨middle,observedDispatch,observedSuffix⟩ := quote_split (n := 3) (m := 7) actual
  obtain ⟨auxiliary,equal,dispatchIp⟩ := eval_cell_dispatch_actual loaded entry high observedDispatch
  subst middle
  have dispatch := eval_cell_dispatch_steps loaded entry high auxiliary
  have sourceRep := eval_readonly_memory rep dispatch.2.2
  have sourceCode : RuntimeCodeLoaded (evalCellDispatch auxiliary st) := by
    intro i bound
    simpa [dispatch.2.2.memory,dispatch.2.2.segments] using loaded i bound
  obtain ⟨headerState,observedHeader,observedTail⟩ := quote_split (n := 4) (m := 3) observedSuffix
  have sameHeader := eval_cell_header_actual sourceCode dispatchIp observedHeader
  subst headerState
  have refinement := eval_quote_execution rep expressionCell argumentCell expressionWord forward loaded entry auxiliary
  have post := refinement.2.2.2 out observedTail
  exact ⟨post.1,post.2,AssemblyLisp.Eval.quoted expressionCell argumentCell⟩

/-- A concrete witness and all admitted complete executions share the full
QUOTE semantics/frame contract. No machine result invariant is an input. -/
theorem eval_quote_refines {effects : AssemblyLisp.PrimitiveEffects}
    {semantic : AssemblyLisp.EvalState} {st : State} {address : Nat} {arguments value rest environment : Ptr}
    (rep : EvalMemoryRep semantic st)
    (expressionCell : AssemblyLisp.fetch semantic (.cell address) = some (.atom 12,arguments))
    (argumentCell : AssemblyLisp.fetch semantic arguments = some (value,rest))
    (expressionWord : st.regs .ax = encodePtr (.cell address)) (forward : st.flags.direction = false)
    (loaded : RuntimeCodeLoaded st) (entry : st.ip = 409) :
    ∃ out : State, ArchitectureCore.Steps 10 st out ∧
      AssocPost st out semantic.data.heap semantic.data.next value ∧ EvalMemoryRep semantic out ∧
      AssemblyLisp.Eval effects semantic (.cell address) environment semantic value [] ∧
      (∀ actual, ArchitectureCore.Steps 10 st actual →
        AssocPost st actual semantic.data.heap semantic.data.next value ∧ EvalMemoryRep semantic actual ∧
        AssemblyLisp.Eval effects semantic (.cell address) environment semantic value []) := by
  have execution := eval_quote_execution rep expressionCell argumentCell expressionWord forward loaded entry false
  exact ⟨evalQuoteRun false st,execution.1,execution.2.1,execution.2.2.1,
    AssemblyLisp.Eval.quoted expressionCell argumentCell,
    fun actual observed => eval_quote_actual_refines rep expressionCell argumentCell expressionWord forward loaded entry observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_quote_execution
#print axioms SectorLisp.X86.eval_quote_actual_refines
#print axioms SectorLisp.X86.eval_quote_refines
