import SectorLisp.X86.PairlisObservedTail

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem observed_pairlis_cancel_two (word : Word) : word-2+2=word := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_sub]
  omega

/-- Actual first allocation11, second allocation9 and tail3 derive the
complete23-instruction binding body. Actual saved caller words provide POP's
parameter operand, and restored SP guards the final JMP. The full next-loop
common entry retains the original reserve and names/spare after both real
allocations. No successful body trace, endpoint or chosen budget is assumed. -/
theorem runtime_pairlis_body_bounded_until {halt : State → Prop}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit reserve ceiling count : Nat}
    {parameters arguments p ps q qs environment : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeCallPre semantic before limit reserve environment) (entry : before.ip=348)
    (covered : 4≤reserve)
    (parameterCell : Lisp.fetch semantic.eval.data.heap parameters=some (p,ps))
    (argumentCell : Lisp.fetch semantic.eval.data.heap arguments=some (q,qs))
    (parameterWord : before.regs .di=encodePtr parameters) (argumentWord : before.regs .si=encodePtr arguments)
    (capacity : semantic.eval.data.next+2<8192)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=23+remaining ∧
      BiosExecutionUntil halt remaining (pairlisBody before) actual world after events ∧
      PairlisBodyPost semantic.eval before (pairlisBody before) p q ps qs environment ∧
      RuntimeCallPre (runtimeAlloc (runtimeAlloc semantic p q) (.cell semantic.eval.data.next) environment)
        (pairlisBody before) limit reserve (.cell (semantic.eval.data.next+1)) := by
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) covered
  obtain ⟨secondCount,firstCost,firstTail,firstPost,firstParent⟩ := runtime_pairlis_observed_first_return
    parent entry covered parameterCell argumentCell parameterWord argumentWord (by omega) bounded excluded observed
  have firstNat : ((pairlisFirst before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [firstPost.stack]
    exact word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have bindingBound : PtrInHeap (runtimeAlloc semantic p q).eval.data.next (.cell semantic.eval.data.next) := by
    change semantic.eval.data.next<semantic.eval.data.next+1
    omega
  have secondCapacity : (runtimeAlloc semantic p q).eval.data.next+1<8192 := by
    change semantic.eval.data.next+1+1<8192
    omega
  obtain ⟨tailCount,secondCost,secondTail,secondPost,secondSpare⟩ := runtime_pairlis_observed_second_return
    firstParent firstPost.returned (by decide) firstPost.binding bindingBound secondCapacity
      (by rw [firstNat]; omega) excluded firstTail
  have returnedNat : ((pairlisSecond (pairlisFirst before)).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [secondPost.stack,firstNat]
  have offsetBound : (before.regs .sp-2).toNat+1<32768 := by
    change (before.regs .sp-BitVec.ofNat 16 2).toNat+1<32768
    rw [word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)]
    have upper := parent.room.upper
    omega
  have saved : loadWord (pairlisSecond (pairlisFirst before)) .ss
      ((pairlisSecond (pairlisFirst before)).regs .sp)=encodePtr ps := by
    rw [secondPost.stack,firstPost.stack]
    exact (secondPost.callerWords (before.regs .sp-2)
      (by rw [firstPost.stack]; omega) offsetBound).trans firstPost.savedTail
  have restoredStack : (pairlisSecond (pairlisFirst before)).regs .sp+2=before.regs .sp := by
    rw [secondPost.stack,firstPost.stack]
    exact observed_pairlis_cancel_two _
  obtain ⟨remaining,tailCost,last,spare,code,ip,envWord,parameterTailWord,argumentTailWord⟩ :=
    runtime_pairlis_tail_bounded_until secondSpare secondPost.code secondPost.returned
      secondPost.newEnvironment saved (secondPost.arguments.trans firstPost.arguments)
      (by rw [returnedNat]; omega) (by simpa only [restoredStack] using bounded) excluded secondTail
  change BiosExecutionUntil halt remaining (pairlisBody before) actual world after events at last
  have reference := pairlis_body_execution parent.representation.runtime.evaluation parameterCell argumentCell
    parameterWord argumentWord parent.environmentWord parent.environmentBound parent.direction parent.code entry capacity
    parent.bx parent.cs parent.ss floor.1 parent.room.upper floor.2.2
  have post := reference.2.1
  have stack : (pairlisBody before).regs .sp=before.regs .sp-BitVec.ofNat 16 0 := by simpa using post.stack
  have room := runtime_stack_room_child
    (output := runtimeAlloc (runtimeAlloc semantic p q) (.cell semantic.eval.data.next) environment)
    (offset := 0) (childReserve := reserve) parent.room (by omega) stack rfl
  have environmentBound : PtrInHeap
      (runtimeAlloc (runtimeAlloc semantic p q) (.cell semantic.eval.data.next) environment).eval.data.next
      (.cell (semantic.eval.data.next+1)) := by
    change semantic.eval.data.next+1<semantic.eval.data.next+1+1
    omega
  have common : RuntimeCallPre
      (runtimeAlloc (runtimeAlloc semantic p q) (.cell semantic.eval.data.next) environment)
      (pairlisBody before) limit reserve (.cell (semantic.eval.data.next+1)) :=
    ⟨spare,post.code,(congrFun post.segments .cs).trans parent.cs,(congrFun post.segments .ss).trans parent.ss,
      (congrFun post.segments .es).trans parent.es,post.bx.trans parent.bx,
      (congrArg (fun flags => flags.direction) post.flags).trans parent.direction,room,post.newEnvironment,environmentBound⟩
  exact ⟨remaining,by omega,last,post,common⟩

/-- The actual recovered TEST AF and semantic nonempty cell determine the
real dispatch. Adding its two instructions to the derived23-step body yields
one25-step Pairlis iteration with full next common entry, saved caller words,
extended environment and exact original Until remainder/world/events.
Finite PairlisCount recursion is the subsequent obligation. -/
theorem runtime_pairlis_iteration_bounded_until {halt : State → Prop}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit reserve ceiling count : Nat}
    {parameters arguments p ps q qs environment : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeCallPre semantic before limit reserve environment) (entry : before.ip=344)
    (covered : 4≤reserve)
    (parameterCell : Lisp.fetch semantic.eval.data.heap parameters=some (p,ps))
    (argumentCell : Lisp.fetch semantic.eval.data.heap arguments=some (q,qs))
    (parameterWord : before.regs .di=encodePtr parameters) (argumentWord : before.regs .si=encodePtr arguments)
    (capacity : semantic.eval.data.next+2<8192)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ auxiliary remaining, count=25+remaining ∧
      BiosExecutionUntil halt remaining (pairlisIteration auxiliary before) actual world after events ∧
      PairlisIterationPost semantic.eval before (pairlisIteration auxiliary before) p q ps qs environment ∧
      RuntimeCallPre (runtimeAlloc (runtimeAlloc semantic p q) (.cell semantic.eval.data.next) environment)
        (pairlisIteration auxiliary before) limit reserve (.cell (semantic.eval.data.next+1)) := by
  obtain ⟨auxiliary,bodyCount,dispatchCost,dispatchTail,dispatchParent,dispatchIp⟩ :=
    runtime_pairlis_nonempty_bounded_until parent entry parameterCell parameterWord bounded excluded observed
  have frame := pairlis_dispatch_frame auxiliary before
  have stack := congrFun frame.registers .sp
  obtain ⟨remaining,bodyCost,tail,post,common⟩ := runtime_pairlis_body_bounded_until dispatchParent dispatchIp
    covered parameterCell argumentCell ((congrFun frame.registers .di).trans parameterWord)
      ((congrFun frame.registers .si).trans argumentWord) capacity
      (by simpa only [stack] using bounded) excluded dispatchTail
  exact ⟨auxiliary,remaining,by omega,tail,pairlis_body_post_transport frame post,common⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_pairlis_body_bounded_until
#print axioms SectorLisp.X86.runtime_pairlis_iteration_bounded_until
