import SectorLisp.X86.PairlisObservedFirstPrep
import SectorLisp.X86.ConsObservedFirstReturn
import SectorLisp.X86.BiosExecutionUntilCut

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Arbitrary actual first binding traces derive their own real five-step
prelude and six-step Cons return. The Cons first-stop cut uses its actual
lower SP, not an assumed count or endpoint. The real heap allocation, saved
parameter tail and original caller frame produce the full typed next entry
at358 with two stack bytes available for the second allocation. Names/spare
and the original outer world/events/remainder are retained. -/
theorem runtime_pairlis_observed_first_return {halt : State → Prop}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit reserve ceiling count : Nat}
    {parameters arguments p ps q qs environment : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeCallPre semantic before limit reserve environment) (entry : before.ip=348)
    (covered : 4≤reserve)
    (parameterCell : Lisp.fetch semantic.eval.data.heap parameters=some (p,ps))
    (argumentCell : Lisp.fetch semantic.eval.data.heap arguments=some (q,qs))
    (parameterWord : before.regs .di=encodePtr parameters) (argumentWord : before.regs .si=encodePtr arguments)
    (capacity : semantic.eval.data.next+1<8192)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=11+remaining ∧
      BiosExecutionUntil halt remaining (pairlisFirst before) actual world after events ∧
      PairlisFirstPost semantic.eval before (pairlisFirst before) p q ps qs ∧
      RuntimeCallPre (runtimeAlloc semantic p q) (pairlisFirst before) limit 2 environment := by
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) covered
  obtain ⟨consSuffixCount,prepCost,consSuffix,called,layout,calledIp,qWord,pWord,qsWord,saved,returnWord⟩ :=
    runtime_pairlis_observed_first_cons_entry parent entry covered parameterCell argumentCell
      parameterWord argumentWord capacity bounded excluded observed
  have calledNat := pairlis_prep_stack_nat (st := before) (by have lower := floor.1; omega)
  have endpoint : ((pairlisPrep5 before).regs .sp).toNat<(actual.regs .sp).toNat := by
    have stopped := bios_until_stopped observed
    by_cases above : ((pairlisPrep5 before).regs .sp).toNat<(actual.regs .sp).toNat
    · exact above
    · have below : (actual.regs .sp).toNat≤ceiling := by rw [calledNat] at above; omega
      exact False.elim ((excluded actual below) stopped)
  obtain ⟨consCount,remaining,returned,next,prefixEvents,tailEvents,cutCost,eventOrder,first,guarded,last⟩ :=
    bios_until_first_cut (cut := fun machine => ((pairlisPrep5 before).regs .sp).toNat<(machine.regs .sp).toNat)
      consSuffix endpoint
  obtain ⟨consCost,stateSame,worldSame,eventsSame,consCpu,consBios⟩ := cons_observed_first_return called.code
    calledIp (cons_space_of_layout layout) called.room.upper first
  rw [stateSame,worldSame] at last
  rw [eventsSame,List.nil_append] at eventOrder
  rw [←eventOrder] at last
  change BiosExecutionUntil halt remaining (pairlisFirst before) actual world after events at last
  have reference := pairlis_first_execution parent.representation.runtime.evaluation parameterCell argumentCell
    parameterWord argumentWord parent.direction parent.code entry capacity parent.bx parent.cs parent.ss
    floor.1 parent.room.upper floor.2.2
  have post := reference.2.2.1
  have lowerFrame := pairlis_first_lower_frame parent.representation.runtime.evaluation parent.code entry capacity
    parent.bx parent.cs parent.ss floor.1 parent.room.upper parent.representation.spare.bounded floor.2.1
  have rep := runtime_lower_frame_rep (output := runtimeAlloc semantic p q) parent.representation
    post.representation rfl rfl lowerFrame
  have stack : (pairlisFirst before).regs .sp=before.regs .sp-BitVec.ofNat 16 2 := by
    simpa using post.stack
  have room := runtime_stack_room_child (output := runtimeAlloc semantic p q) (offset := 2) (childReserve := 2)
    parent.room (by simpa using covered) stack rfl
  have environmentBound : PtrInHeap (runtimeAlloc semantic p q).eval.data.next environment :=
    ptrInHeap_mono (by change semantic.eval.data.next≤semantic.eval.data.next+1; omega) parent.environmentBound
  have common : RuntimeCallPre (runtimeAlloc semantic p q) (pairlisFirst before) limit 2 environment :=
    ⟨rep,post.code,(congrFun post.segments .cs).trans parent.cs,(congrFun post.segments .ss).trans parent.ss,
      (congrFun post.segments .es).trans parent.es,post.bx.trans parent.bx,
      (congrArg (fun flags => flags.direction) post.flags).trans parent.direction,room,
      post.environment.trans parent.environmentWord,environmentBound⟩
  exact ⟨remaining,by omega,last,post,common⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_pairlis_observed_first_return
