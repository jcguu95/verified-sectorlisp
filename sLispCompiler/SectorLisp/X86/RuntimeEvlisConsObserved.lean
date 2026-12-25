import SectorLisp.X86.EvlisObservedTailReturn
import SectorLisp.X86.EvlisConsObservedFirstReturn

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The nonempty concrete Evlis constructor lifts uniform head Eval and tail
Evlis observed IHs into the complete common observed goal. Both actual child
first returns, saved pre-head tail, saved head value and final Cons7 are
recovered from the same original trace. Concrete head Eval supplies the
sibling invariant; actual frames supply both entries, resources and caller
composition. Final allocation capacity is explicit. The two uniform IHs
remain mutual-recursion obligations, with no child endpoint/count oracle. -/
theorem runtime_evlis_cons_observed_goal_of_callees
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle final : AssemblyConcrete.RuntimeEvalState} {limit headReserve tailReserve : Nat}
    {items head tail environment value tailValues : Ptr} {firstEvents secondEvents : List BiosEvent}
    (nonNil : items≠.atom 0) (itemsCell : AssemblyLisp.fetch input.eval items=some (head,tail))
    (headRun : AssemblyConcrete.Eval readerContext printContext input head environment middle value firstEvents)
    (capacity : final.eval.data.next+1<8192)
    (headIH : RuntimeEvalObservedGoal input middle limit headReserve head environment value firstEvents)
    (tailIH : RuntimeEvlisObservedGoal middle final limit tailReserve tail environment tailValues secondEvents) :
    RuntimeEvlisObservedGoal input (AssemblyConcrete.runtimeAlloc final value tailValues) limit
      (AssemblyConcrete.evlisStackReserve headReserve tailReserve) items environment (.cell final.eval.data.next)
      (firstEvents++secondEvents) := by
  intro before parent invariant count actual after actualEvents observed
  obtain ⟨auxiliary,headCount,headRemainder,headReturned,headTailEvents,headCost,headOrder,
      headFirst,headGuarded,headLast,headPost,headRep,headEntry,frame,dispatchIp⟩ :=
    runtime_evlis_observed_head_return parent invariant itemsCell nonNil headIH observed
  have dispatchSp := congrFun frame.registers .sp
  have transfer := evlis_dispatch_tail_frame parent.representation.runtime.evaluation parent.code auxiliary
  have dispatchRep := runtime_spare_readonly_rep parent.representation transfer.representation frame.memory frame.segments
  have stack : (evlisDispatch auxiliary before).regs .sp=before.regs .sp-BitVec.ofNat 16 0 := by
    simpa using dispatchSp
  have dispatchRoom := runtime_stack_room_child parent.room (offset := 0)
    (childReserve := AssemblyConcrete.evlisStackReserve headReserve tailReserve) (by omega) stack rfl
  have dispatchCall := runtime_call_pre_control_frame parent.toRuntimeCallPre dispatchRep dispatchRoom transfer.code frame.segments
    (congrFun frame.registers .bx) frame.direction (congrFun frame.registers .dx)
  have middleInvariant := runtime_eval_recursive_invariant headEntry invariant headRun
  have tailTrace : BiosExecutionUntil
      (fun current => ((evlisDispatch auxiliary before).regs .sp).toNat<(current.regs .sp).toNat)
      headRemainder headReturned actual middle.eval.world after headTailEvents := by
    simpa only [dispatchSp] using headLast
  obtain ⟨tailCount,consCount,tailReturned,consEvents,tailCost,tailOrder,tailFirst,tailGuarded,consLast,
      remainderPost,finalRep,tailSetup,tailEntry⟩ := runtime_evlis_observed_tail_return
    dispatchCall headRun headPost headRep middleInvariant tailIH tailTrace
  have bounds := AssemblyConcrete.evlis_stack_reserve_bounds headReserve tailReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  have returnedStack : tailReturned.regs .sp=before.regs .sp-2 := by
    rw [remainderPost.stack,headPost.stack,dispatchSp]
  have returnedNat : (tailReturned.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [returnedStack]
    exact word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have returnedLower : 512≤(tailReturned.regs .sp).toNat := by rw [returnedNat]; have lower := floor.1; omega
  have returnedUpper : (tailReturned.regs .sp).toNat+3<32768 := by
    rw [returnedNat]
    have upper := parent.room.upper
    have lower := floor.1
    omega
  have ceiling : (tailReturned.regs .sp).toNat+2=(before.regs .sp).toNat := by
    rw [returnedNat]
    have lower := floor.1
    omega
  have consTrace : BiosExecutionUntil
      (fun current => (tailReturned.regs .sp).toNat+2<(current.regs .sp).toNat)
      consCount tailReturned actual final.eval.world after consEvents := by
    simpa only [ceiling,dispatchSp] using consLast
  have returnedBx : tailReturned.regs .bx=2 :=
    remainderPost.bx.trans (headPost.bx.trans ((congrFun frame.registers .bx).trans parent.bx))
  have returnedCs : tailReturned.segments .cs=0x7c0 :=
    (congrFun remainderPost.segments .cs).trans ((congrFun headPost.segments .cs).trans
      ((congrFun frame.segments .cs).trans parent.cs))
  have returnedSs : tailReturned.segments .ss=0x7c0 :=
    (congrFun remainderPost.segments .ss).trans ((congrFun headPost.segments .ss).trans
      ((congrFun frame.segments .ss).trans parent.ss))
  obtain ⟨consCost,same,worldSound,eventSound,consPost,allocatedRep,consCpu,consBios⟩ :=
    evlis_cons_runtime_observed_first_return finalRep remainderPost.savedHead remainderPost.resultWord
      remainderPost.headBound remainderPost.resultBound remainderPost.code remainderPost.entry capacity
      returnedBx returnedCs returnedSs returnedLower returnedUpper consTrace
  have dispatchLower : 516≤((evlisDispatch auxiliary before).regs .sp).toNat := by rw [dispatchSp]; exact floor.1
  have dispatchUpper : ((evlisDispatch auxiliary before).regs .sp).toNat+1<32768 := by rw [dispatchSp]; exact parent.room.upper
  have continuationPost := evlis_nonempty_procedure_post headPost remainderPost consPost dispatchLower dispatchUpper
  have callerPost := evlis_dispatch_post_compose parent.representation.runtime.evaluation parent.code auxiliary
    continuationPost parent.room.upper
  have eventOrder : actualEvents=firstEvents++secondEvents := by
    rw [headOrder,tailOrder,eventSound,List.append_nil]
  exact ⟨callerPost,allocatedRep,eventOrder,worldSound,bios_until_steps observed,bios_until_raw observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_evlis_cons_observed_goal_of_callees
