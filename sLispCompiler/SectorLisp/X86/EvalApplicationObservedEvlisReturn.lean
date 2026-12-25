import SectorLisp.X86.EvalApplicationObservedEvlisEntry
import SectorLisp.X86.RuntimeObservedGoals
import SectorLisp.X86.BiosExecutionUntilCut
import SectorLisp.X86.EvalEvlisBridge

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The original actual Eval application run is cut at Evlis's own first
return. The uniform Evlis observed IH derives real return435, the original
saved function/mark/environment, full represented names/spare and exact child
events/world. The outer guarded prefix and actual Apply/GC remainder remain
available. No child endpoint/count/post is assumed; the uniform IH is still
an obligation for the full semantic mutual recursor. -/
theorem runtime_eval_application_observed_evlis_return {policy : AssemblyConcrete.StackPolicy}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {before actual : State}
    {limit address evlisReserve applyReserve count : Nat}
    {function arguments environment values result : Ptr}
    {firstEvents actualEvents : List BiosEvent} {after : BiosWorld}
    (parent : RuntimeEvalEntry input before limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment)
    (invariant : RuntimeRecursiveInvariant input)
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (evlisIH : RuntimeEvlisObservedGoal input middle limit evlisReserve arguments environment values firstEvents)
    (observed : BiosExecutionUntil
      (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      count before actual input.eval.world after actualEvents) :
    ∃ auxiliary evlisCount remaining returned tailEvents,
      count=14+evlisCount+remaining ∧ actualEvents=firstEvents++tailEvents ∧
      BiosExecutionUntil
        (fun machine => ((evalApplicationPrep4 (evalCondRun auxiliary before)).regs .sp).toNat<
          (machine.regs .sp).toNat)
        evlisCount (evalApplicationPrep4 (evalCondRun auxiliary before)) returned
        input.eval.world middle.eval.world firstEvents ∧
      BiosExecutionPrefix
        (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
        evlisCount (evalApplicationPrep4 (evalCondRun auxiliary before)) returned
        input.eval.world middle.eval.world firstEvents ∧
      BiosExecutionUntil
        (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
        remaining returned actual middle.eval.world after tailEvents ∧
      EvalApplicationEvlisReturnPost input.eval middle.eval (evalCondRun auxiliary before)
        returned function values environment ∧
      RuntimeSpareRep middle returned limit ∧
      EvalApplicationEntryPost input.eval before (evalCondRun auxiliary before) function arguments ∧
      RuntimeEvlisEntry input (evalApplicationPrep4 (evalCondRun auxiliary before))
        limit evlisReserve arguments environment := by
  obtain ⟨auxiliary,suffixCount,prefixCost,suffix,dispatchPost,setup,childEntry⟩ :=
    runtime_eval_application_observed_evlis_entry parent cell notQuote notCond (Nat.le_refl _)
      (fun machine below crossed => by omega) observed
  have dispatchParent := runtime_application_call_pre_of_dispatch parent dispatchPost
  have bounds := AssemblyConcrete.application_stack_reserve_bounds policy current result evlisReserve applyReserve
  have floor := runtime_stack_room_prefix_floor dispatchParent.room (used := 8) (by omega)
  have firstNat : ((evalCondRun auxiliary before).regs .sp-2).toNat=
      ((evalCondRun auxiliary before).regs .sp).toNat-2 :=
    word_decrement_toNat ((evalCondRun auxiliary before).regs .sp) 2 (by have lower := floor.1; omega)
  have secondNat : ((evalCondRun auxiliary before).regs .sp-2-2).toNat=
      ((evalCondRun auxiliary before).regs .sp-2).toNat-2 :=
    word_decrement_toNat ((evalCondRun auxiliary before).regs .sp-2) 2
      (by rw [firstNat]; have lower := floor.1; omega)
  have thirdNat : ((evalCondRun auxiliary before).regs .sp-2-2-2).toNat=
      ((evalCondRun auxiliary before).regs .sp-2-2).toNat-2 :=
    word_decrement_toNat ((evalCondRun auxiliary before).regs .sp-2-2) 2
      (by rw [secondNat,firstNat]; have lower := floor.1; omega)
  have fourthNat : ((evalCondRun auxiliary before).regs .sp-2-2-2-2).toNat=
      ((evalCondRun auxiliary before).regs .sp-2-2-2).toNat-2 :=
    word_decrement_toNat ((evalCondRun auxiliary before).regs .sp-2-2-2) 2
      (by rw [thirdNat,secondNat,firstNat]; have lower := floor.1; omega)
  have dispatchSp := dispatchPost.frame.registers .sp (by decide) (by decide) (by decide)
  have calledNat : ((evalApplicationPrep4 (evalCondRun auxiliary before)).regs .sp).toNat=
      (before.regs .sp).toNat-8 := by
    rw [setup.stack,fourthNat,thirdNat,secondNat,firstNat,dispatchSp]
    omega
  have endpoint : ((evalApplicationPrep4 (evalCondRun auxiliary before)).regs .sp).toNat<
      (actual.regs .sp).toNat := by
    have crossed := bios_until_stopped observed
    rw [calledNat]
    omega
  obtain ⟨evlisCount,remaining,returned,next,prefixEvents,tailEvents,cost,eventOrder,first,guarded,last⟩ :=
    bios_until_first_cut
      (cut := fun machine => ((evalApplicationPrep4 (evalCondRun auxiliary before)).regs .sp).toNat<
        (machine.regs .sp).toNat) suffix endpoint
  obtain ⟨callee,represented,eventSound,worldSound,actualCpu,actualBios⟩ :=
    evlisIH (evalApplicationPrep4 (evalCondRun auxiliary before)) childEntry invariant
      evlisCount returned next prefixEvents first
  have returnedPost := eval_application_evlis_return_bridge setup callee dispatchParent.environmentWord
    dispatchPost.entry dispatchParent.ss floor.1 dispatchParent.room.upper
  rw [eventSound,worldSound] at first guarded
  rw [worldSound] at last
  rw [eventSound] at eventOrder
  exact ⟨auxiliary,evlisCount,remaining,returned,tailEvents,by omega,eventOrder,first,guarded,last,
    returnedPost,represented,dispatchPost,childEntry⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_eval_application_observed_evlis_return
