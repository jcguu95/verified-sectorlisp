import SectorLisp.X86.EvalApplicationObservedEvlisReturn
import SectorLisp.X86.EvalApplicationObservedApplyEntry

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The actual application trace supplies both child first returns and the
real GC440 input. Full concrete Evlis/Apply semantics transport the recursive
invariants between uniform child IHs. The actual saved mark/environment/caller
words come from their derived posts. Exact child event order, the original
outer GC remainder, full runtime/spare and current invariant are conclusions;
neither a successful callee endpoint nor a GC result is an input premise. -/
theorem runtime_eval_application_observed_apply_return {policy : AssemblyConcrete.StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {before actual : State}
    {limit address evlisReserve applyReserve count : Nat}
    {function arguments environment values result : Ptr}
    {firstEvents secondEvents actualEvents : List BiosEvent} {after : BiosWorld}
    (parent : RuntimeEvalEntry input before limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment)
    (invariant : RuntimeRecursiveInvariant input)
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (applyRun : AssemblyConcrete.Apply readerContext printContext middle function values environment current result secondEvents)
    (evlisIH : RuntimeEvlisObservedGoal input middle limit evlisReserve arguments environment values firstEvents)
    (applyIH : RuntimeApplyObservedGoal middle current limit applyReserve function values environment result secondEvents)
    (observed : BiosExecutionUntil
      (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      count before actual input.eval.world after actualEvents) :
    ∃ auxiliary evlisCount applyCount remaining gcEntry gcEvents,
      count=14+evlisCount+3+applyCount+remaining ∧
      actualEvents=firstEvents++secondEvents++gcEvents ∧
      BiosExecutionUntil
        (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
        remaining gcEntry actual current.eval.world after gcEvents ∧
      EvalApplicationGcPre input.eval current.eval (evalCondRun auxiliary before) gcEntry result environment ∧
      RuntimeSpareRep current gcEntry limit ∧ RuntimeRecursiveInvariant current ∧
      EvalApplicationEntryPost input.eval before (evalCondRun auxiliary before) function arguments := by
  obtain ⟨auxiliary,evlisCount,continuationCount,returned,continuationEvents,firstCost,firstEventOrder,
      evlisFirst,evlisGuarded,continuation,returnedPost,returnedRep,dispatchPost,evlisEntry⟩ :=
    runtime_eval_application_observed_evlis_return parent invariant cell notQuote notCond evlisIH observed
  have middleInvariant := runtime_evlis_recursive_invariant evlisEntry invariant evlisRun
  have dispatchParent := runtime_application_call_pre_of_dispatch parent dispatchPost
  have dispatchSp := dispatchPost.frame.registers .sp (by decide) (by decide) (by decide)
  obtain ⟨applySuffixCount,applyPrefixCost,applySuffix,applySetup,applyEntry⟩ :=
    runtime_eval_application_observed_apply_entry (ceiling := (before.regs .sp).toNat)
      dispatchParent evlisRun returnedPost returnedRep
      (by simpa only [dispatchSp] using (Nat.le_refl (before.regs .sp).toNat))
      (fun machine below crossed => by omega) continuation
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
  have calledNat : ((evalApplyPrep3 returned).regs .sp).toNat=(before.regs .sp).toNat-6 := by
    rw [applySetup.stack,returnedPost.stack,thirdNat,secondNat,firstNat,dispatchSp]
    omega
  have endpoint : ((evalApplyPrep3 returned).regs .sp).toNat<(actual.regs .sp).toNat := by
    have crossed := bios_until_stopped observed
    rw [calledNat]
    omega
  obtain ⟨applyCount,remaining,gcEntry,next,prefixEvents,gcEvents,secondCost,secondEventOrder,
      applyFirst,applyGuarded,gcTail⟩ :=
    bios_until_first_cut (cut := fun machine => ((evalApplyPrep3 returned).regs .sp).toNat<
      (machine.regs .sp).toNat) applySuffix endpoint
  obtain ⟨callee,represented,eventSound,worldSound,actualCpu,actualBios⟩ :=
    applyIH (evalApplyPrep3 returned) applyEntry middleInvariant applyCount gcEntry next prefixEvents applyFirst
  have gcPre := eval_application_apply_return_bridge returnedPost applySetup callee
    dispatchParent.environmentWord dispatchParent.environmentBound dispatchParent.ss floor.1 dispatchParent.room.upper
  have currentInvariant := runtime_apply_recursive_invariant applyEntry middleInvariant applyRun
  rw [worldSound] at gcTail
  rw [eventSound] at secondEventOrder
  rw [secondEventOrder] at firstEventOrder
  have eventOrder : actualEvents=firstEvents++secondEvents++gcEvents := by
    simpa only [List.append_assoc] using firstEventOrder
  exact ⟨auxiliary,evlisCount,applyCount,remaining,gcEntry,gcEvents,by omega,eventOrder,gcTail,
    gcPre,represented,currentInvariant,dispatchPost⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_eval_application_observed_apply_return
