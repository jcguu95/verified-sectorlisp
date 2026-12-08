import SectorLisp.X86.EvalCellObservedEntry
import SectorLisp.X86.EvalRuntimeApplicationDispatch
import SectorLisp.X86.RuntimeChildCallEntry

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem observed_application_first_frame (before : State) :
    EvalReadOnly before (evalCond1 before) := by
  have genericFrame : ∀ target : Word, EvalReadOnly before (setIp before target) := by
    intro target
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  unfold evalCond1
  simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,SectorLisp.X86.execute]
  split <;> exact genericFrame _

/-- The actual JE422/CMP424/JE427 suffix falls through to application429.
Both comparisons are justified by bounded operator identity. CPU inversion
retains the original first-stop remainder, world and events at every head. -/
theorem eval_application_tail_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=422)
    (notQuote : before.flags.zero=false) (notCond : before.regs .ax≠BitVec.ofNat 16 18)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (evalCond3 before) actual world after events ∧
      RuntimeCodeLoaded (evalCond3 before) ∧ EvalReadOnly before (evalCond3 before) ∧
      (evalCond3 before).ip=429 := by
  have firstIp : (evalCond1 before).ip=424 := by
    unfold evalCond1
    simp only [evalCellSiteInstruction,RuntimeCore.execute,LogicCore.execute,FullCore.execute,
      SectorLisp.X86.execute,conditionHolds,notQuote,setIp]
    rw [entry]
    simp [setIp]
  have secondIp : (evalCond2 before).ip=427 := by
    simp only [evalCond2,evalCellSiteInstruction,RuntimeCore.execute,setIp]
    rw [firstIp]
    decide
  obtain ⟨count1,cost1,tail1⟩ :=
    eval_cell_until_cpu_head code .quoteBranch entry (excluded _ bounded) observed
  change BiosExecutionUntil halt count1 (evalCond1 before) actual world after events at tail1
  have firstFrame := observed_application_first_frame before
  have firstCode : RuntimeCodeLoaded (evalCond1 before) := by
    intro index inside
    simpa only [firstFrame.memory,firstFrame.segments] using code index inside
  have firstSp := congrFun firstFrame.registers .sp
  obtain ⟨count2,cost2,tail2⟩ := eval_cell_until_cpu_head firstCode .condCompare firstIp
    (excluded _ (by simpa only [firstSp] using bounded)) tail1
  change BiosExecutionUntil halt count2 (evalCond2 before) actual world after events at tail2
  have secondCode : RuntimeCodeLoaded (evalCond2 before) := firstCode
  have secondSp : (evalCond2 before).regs .sp=before.regs .sp :=
    (show (evalCond2 before).regs .sp=(evalCond1 before).regs .sp from rfl).trans firstSp
  obtain ⟨remaining,cost3,tail3⟩ := eval_cell_until_cpu_head secondCode .condBranch secondIp
    (excluded _ (by simpa only [secondSp] using bounded)) tail2
  change BiosExecutionUntil halt remaining (evalCond3 before) actual world after events at tail3
  have frame := eval_cond_tail_frame before
  have complete := eval_application_branch_tail_execution code entry notQuote notCond
  exact ⟨remaining,by omega,tail3,complete.2.2.1,frame,complete.2.1⟩

/-- An unrestricted actual application run supplies its own ten-instruction
dispatch. Actual TEST AF is retained, current typed heap reads derive the
operator/arguments and both untaken branches, and the same guarded remainder
is returned at429. No callee completion or desired endpoint is an input. -/
theorem eval_application_bounded_until {halt : State → Prop} {ceiling count address : Nat}
    {semantic : AssemblyLisp.EvalState} {before actual : State} {function arguments : Ptr}
    {world after : BiosWorld} {events : List BiosEvent}
    (rep : EvalMemoryRep semantic before)
    (cell : AssemblyLisp.fetch semantic (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (word : before.regs .ax=encodePtr (.cell address)) (forward : before.flags.direction=false)
    (code : RuntimeCodeLoaded before) (entry : before.ip=409)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ auxiliary remaining, count=10+remaining ∧
      BiosExecutionUntil halt remaining (evalCondRun auxiliary before) actual world after events ∧
      EvalApplicationEntryPost semantic before (evalCondRun auxiliary before) function arguments := by
  obtain ⟨auxiliary,headerCount,dispatchCost,dispatchTail,dispatchCode,dispatchFrame,dispatchIp⟩ :=
    eval_cell_bounded_until_dispatch code entry (eval_cell_word_high rep.heap cell word) bounded excluded observed
  have dispatchSp := congrFun dispatchFrame.registers .sp
  obtain ⟨suffixCount,headerCost,headerTail,headerCode,headerFrame,headerIp⟩ :=
    eval_cell_bounded_until_header dispatchCode dispatchIp
      (by simpa only [dispatchSp] using bounded) excluded dispatchTail
  have sourceRep := eval_readonly_memory rep dispatchFrame
  have sourceWord := (congrFun dispatchFrame.registers .ax).trans word
  have header := eval_cell_header_execution sourceRep cell sourceWord
    (dispatchFrame.direction.trans forward) dispatchCode dispatchIp
  have words := assembly_fetch_words sourceRep cell
  have notQuoteWord : encodePtr function≠BitVec.ofNat 16 12 := by
    intro equal
    apply notQuote
    apply encodePtr_injective rep.heap.capacity header.2.1.functionBound
      (show PtrInHeap semantic.data.next (.atom 12) from by change 12<32768; decide)
    simpa only [encodePtr] using equal
  have notCondWord : encodePtr function≠BitVec.ofNat 16 18 := by
    intro equal
    apply notCond
    apply encodePtr_injective rep.heap.capacity header.2.1.functionBound
      (show PtrInHeap semantic.data.next (.atom 18) from by change 18<32768; decide)
    simpa only [encodePtr] using equal
  have quoteFlag : (evalCell4 (evalCellDispatch auxiliary before)).flags.zero=false := by
    change ((loadWord (evalCellDispatch auxiliary before) .ds
      ((evalCellDispatch auxiliary before).regs .ax)-BitVec.ofNat 16 12) == 0)=false
    rw [sourceWord,words.2.1]
    exact eval_subtract_beq_zero_false notQuoteWord
  have condWord : (evalCell4 (evalCellDispatch auxiliary before)).regs .ax≠BitVec.ofNat 16 18 := by
    rw [header.2.1.functionWord]
    exact notCondWord
  have headerSp : (evalCell4 (evalCellDispatch auxiliary before)).regs .sp=before.regs .sp :=
    (headerFrame.registers .sp (by decide) (by decide) (by decide)).trans dispatchSp
  obtain ⟨remaining,suffixCost,tail,suffixCode,suffixFrame,suffixIp⟩ :=
    eval_application_tail_bounded_until headerCode headerIp quoteFlag condWord
      (by simpa only [headerSp] using bounded) excluded headerTail
  have post := (eval_application_dispatch_execution rep cell notQuote notCond word forward code entry auxiliary).2.1
  exact ⟨auxiliary,remaining,by omega,tail,post⟩

/-- The observed429 dispatch post transports full names/spare representation,
the original environment and shared application room from uniform Eval409.
This read-only prefix leaves SP unchanged; no child reserve is assumed. -/
theorem runtime_application_call_pre_of_dispatch {policy : AssemblyConcrete.StackPolicy}
    {input current : AssemblyConcrete.RuntimeEvalState} {before dispatch : State}
    {limit address evlisReserve applyReserve : Nat} {function arguments environment result : Ptr}
    (parent : RuntimeEvalEntry input before limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment)
    (post : EvalApplicationEntryPost input.eval before dispatch function arguments) :
    RuntimeCallPre input dispatch limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve) environment := by
  have rep := runtime_spare_readonly_rep parent.representation post.representation post.frame.memory post.frame.segments
  have room := eval_application_dispatch_stack_room parent.room post
  exact runtime_call_pre_control_frame parent.toRuntimeCallPre rep room post.code post.frame.segments
    (post.frame.registers .bx (by decide) (by decide) (by decide)) post.frame.direction
    (post.frame.registers .dx (by decide) (by decide) (by decide))

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_application_tail_bounded_until
#print axioms SectorLisp.X86.eval_application_bounded_until
#print axioms SectorLisp.X86.runtime_application_call_pre_of_dispatch
