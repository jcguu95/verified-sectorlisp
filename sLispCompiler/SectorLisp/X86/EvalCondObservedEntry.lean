import SectorLisp.X86.EvalCellObservedEntry
import SectorLisp.X86.EvalCondBios
import SectorLisp.X86.RuntimeObservedGoals

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem observed_cond_first_frame (before : State) : EvalReadOnly before (evalCond1 before) := by
  have genericFrame : ∀ target : Word, EvalReadOnly before (setIp before target) := by
    intro target
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  unfold evalCond1
  simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute]
  split <;> exact genericFrame _

private theorem observed_cond_ips {st : State} (entry : st.ip = 422) (notQuote : st.flags.zero = false)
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

/-- The actual JE422/CMP424/JE427 COND suffix retains the same observed
first-stop remainder. Typed operator18 derives both branch addresses. Every
input SP stays below the outer caller ceiling; no Evcon result is assumed. -/
theorem eval_cond_tail_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=422)
    (notQuote : before.flags.zero=false) (operatorWord : before.regs .ax=18)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (evalCond3 before) actual world after events ∧
      RuntimeCodeLoaded (evalCond3 before) ∧ EvalReadOnly before (evalCond3 before) ∧ (evalCond3 before).ip=390 := by
  have ips := observed_cond_ips entry notQuote operatorWord
  obtain ⟨count1,cost1,tail1⟩ := eval_cell_until_cpu_head code .quoteBranch entry (excluded _ bounded) observed
  change BiosExecutionUntil halt count1 (evalCond1 before) actual world after events at tail1
  have firstFrame := observed_cond_first_frame before
  have firstCode : RuntimeCodeLoaded (evalCond1 before) := by
    intro index inside
    simpa only [firstFrame.memory,firstFrame.segments] using code index inside
  have firstSp := congrFun firstFrame.registers .sp
  obtain ⟨count2,cost2,tail2⟩ := eval_cell_until_cpu_head firstCode .condCompare ips.1
    (excluded _ (by simpa only [firstSp] using bounded)) tail1
  change BiosExecutionUntil halt count2 (evalCond2 before) actual world after events at tail2
  have secondCode : RuntimeCodeLoaded (evalCond2 before) := firstCode
  have secondSp : (evalCond2 before).regs .sp=before.regs .sp :=
    (show (evalCond2 before).regs .sp=(evalCond1 before).regs .sp from rfl).trans firstSp
  obtain ⟨remaining,cost3,tail3⟩ := eval_cell_until_cpu_head secondCode .condBranch ips.2.1
    (excluded _ (by simpa only [secondSp] using bounded)) tail2
  change BiosExecutionUntil halt remaining (evalCond3 before) actual world after events at tail3
  have frame := eval_cond_tail_frame before
  have outCode : RuntimeCodeLoaded (evalCond3 before) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using code index inside
  exact ⟨remaining,by omega,tail3,outCode,frame,ips.2.2⟩

/-- Arbitrary actual conditional Eval first return traverses the ten decoded
COND dispatch instructions before the same original Evcon tail. Actual TEST
AF is retained, current field reads derive operator18 and clauses, and the
complete actual Evcon entry post is a conclusion rather than a child oracle. -/
theorem eval_cond_bounded_until {halt : State → Prop} {ceiling count address : Nat}
    {semantic : AssemblyLisp.EvalState} {before actual : State} {clauses : Ptr}
    {world after : BiosWorld} {events : List BiosEvent}
    (rep : EvalMemoryRep semantic before)
    (cell : AssemblyLisp.fetch semantic (.cell address)=some (.atom 18,clauses))
    (word : before.regs .ax=encodePtr (.cell address)) (forward : before.flags.direction=false)
    (code : RuntimeCodeLoaded before) (entry : before.ip=409)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ auxiliary remaining, count=10+remaining ∧
      BiosExecutionUntil halt remaining (evalCondRun auxiliary before) actual world after events ∧
      EvalCondEntryPost semantic before (evalCondRun auxiliary before) clauses := by
  obtain ⟨auxiliary,headerCount,dispatchCost,dispatchTail,dispatchCode,dispatchFrame,dispatchIp⟩ :=
    eval_cell_bounded_until_dispatch code entry (eval_cell_word_high rep.heap cell word) bounded excluded observed
  have dispatchSp := congrFun dispatchFrame.registers .sp
  obtain ⟨suffixCount,headerCost,headerTail,headerCode,headerFrame,headerIp⟩ :=
    eval_cell_bounded_until_header dispatchCode dispatchIp
      (by simpa only [dispatchSp] using bounded) excluded dispatchTail
  have sourceRep := eval_readonly_memory rep dispatchFrame
  have sourceWord := (congrFun dispatchFrame.registers .ax).trans word
  have header := eval_cell_header_execution sourceRep cell sourceWord (dispatchFrame.direction.trans forward) dispatchCode dispatchIp
  have operatorWord : loadWord (evalCellDispatch auxiliary before) .ds
      ((evalCellDispatch auxiliary before).regs .ax)=18 := by
    rw [sourceWord]
    exact (assembly_fetch_words sourceRep cell).2.1
  have notQuote : (evalCell4 (evalCellDispatch auxiliary before)).flags.zero=false := by
    change ((loadWord (evalCellDispatch auxiliary before) .ds
      ((evalCellDispatch auxiliary before).regs .ax)-BitVec.ofNat 16 12) == 0)=false
    rw [operatorWord]
    decide
  have headerSp : (evalCell4 (evalCellDispatch auxiliary before)).regs .sp=before.regs .sp :=
    (headerFrame.registers .sp (by decide) (by decide) (by decide)).trans dispatchSp
  obtain ⟨remaining,suffixCost,tail,suffixCode,suffixFrame,suffixIp⟩ :=
    eval_cond_tail_bounded_until headerCode headerIp notQuote header.2.1.functionWord
      (by simpa only [headerSp] using bounded) excluded headerTail
  have post := (eval_cond_dispatch_execution rep cell word forward code entry auxiliary).2.1
  exact ⟨auxiliary,remaining,by omega,tail,post⟩

/-- The actual conditional entry frame transports the complete uniform
representation, original environment and all RAM/stack conditions to Evcon.
This is a tail transfer at unchanged SP, so it consumes no extra stack reserve. -/
theorem runtime_evcon_entry_of_cond {input : AssemblyConcrete.RuntimeEvalState} {before child : State}
    {limit reserve address : Nat} {clauses environment : Ptr}
    (parent : RuntimeEvalEntry input before limit reserve (.cell address) environment)
    (post : EvalCondEntryPost input.eval before child clauses) :
    RuntimeEvconEntry input child limit reserve clauses environment := by
  have frame := eval_cond_entry_tail_frame post
  have rep := runtime_spare_readonly_rep parent.representation post.representation post.frame.memory post.frame.segments
  have zeroStack : child.regs .sp=before.regs .sp-BitVec.ofNat 16 0 := by simpa using frame.stack
  have room := runtime_stack_room_child (output := input) (offset := 0) (childReserve := reserve)
    parent.room (by omega) zeroStack rfl
  have call := runtime_call_pre_control_frame parent.toRuntimeCallPre rep room post.code frame.segments frame.bx frame.direction frame.environment
  exact {toRuntimeCallPre := call,entry := post.entry,clausesWord := post.clausesWord,clausesBound := post.clausesBound}

/-- The conditional Eval constructor lifts the uniform Evcon observed-goal
induction hypothesis. Actual arbitrary first return derives its own dispatch,
child entry and guarded remainder; the original complete caller post and
exact events/world are then recovered. The Evcon IH is explicit and must be
discharged by the full mutual recursor, not supplied as a machine endpoint. -/
theorem runtime_eval_cond_observed_goal_of_evcon {input output : AssemblyConcrete.RuntimeEvalState}
    {limit reserve address : Nat} {clauses environment result : Ptr} {events : List BiosEvent}
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (.atom 18,clauses))
    (evcon : RuntimeEvconObservedGoal input output limit reserve clauses environment result events) :
    RuntimeEvalObservedGoal input output limit reserve (.cell address) environment result events := by
  intro before parent invariant count actual after actualEvents observed
  have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
      ¬(before.regs .sp).toNat<(current.regs .sp).toNat := by
    intro current bounded
    omega
  obtain ⟨auxiliary,remaining,cost,tail,post⟩ := eval_cond_bounded_until parent.representation.runtime.evaluation
    cell parent.expressionWord parent.direction parent.code parent.entry (Nat.le_refl _) excluded observed
  have child := runtime_evcon_entry_of_cond parent post
  have frame := eval_cond_entry_tail_frame post
  have firstChild : BiosExecutionUntil
      (fun current => ((evalCondRun auxiliary before).regs .sp).toNat<(current.regs .sp).toNat)
      remaining (evalCondRun auxiliary before) actual input.eval.world after actualEvents := by
    simpa only [frame.stack] using tail
  obtain ⟨childPost,rep,eventSound,worldSound,childCpu,childBios⟩ :=
    evcon (evalCondRun auxiliary before) child invariant remaining actual after actualEvents firstChild
  exact ⟨eval_tail_post_compose frame childPost parent.room.upper,rep,eventSound,worldSound,
    bios_until_steps observed,bios_until_raw observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_cond_tail_bounded_until
#print axioms SectorLisp.X86.eval_cond_bounded_until
#print axioms SectorLisp.X86.runtime_evcon_entry_of_cond
#print axioms SectorLisp.X86.runtime_eval_cond_observed_goal_of_evcon
