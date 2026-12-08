import SectorLisp.X86.EvalApplicationObservedApplyReturn
import SectorLisp.X86.EvalRuntimeGcObservedSpare
import SectorLisp.AssemblyConcreteGcStack

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The ordinary concrete Eval application constructor lifts two uniform
observed child IHs into the common unrestricted Eval observed goal. Its actual
dispatch14, Evlis first return, Apply prefix3 and Apply first return supply
GC440's full frame/spare input. Fitting semantic GC depth and whole parent
room derive the actual collector stack/spare floors; concrete child semantics
derive current validity and old atomic pointers. Actual GC returns the fixed
car-first heap/root and exact joined BIOS events to the original caller.
The two child IHs still require the full mutual semantic recursor. -/
theorem runtime_eval_application_observed_goal_of_callees {policy : AssemblyConcrete.StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {limit address evlisReserve applyReserve next : Nat}
    {function arguments values environment result root : Ptr} {heap : Heap}
    {firstEvents secondEvents : List BiosEvent}
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (applyRun : AssemblyConcrete.Apply readerContext printContext middle function values environment current result secondEvents)
    (profile : AssemblyLisp.CarFirstHeapCollect input.eval.data.next current.eval.data.heap
      current.eval.data.next result heap next root)
    (fits : AssemblyConcrete.GcStackFits policy current result)
    (capacity : ∀ v, Represents current.eval.data.heap result v → current.eval.data.next+v.cells<8192)
    (evlisIH : RuntimeEvlisObservedGoal input middle limit evlisReserve arguments environment values firstEvents)
    (applyIH : RuntimeApplyObservedGoal middle current limit applyReserve function values environment result secondEvents) :
    RuntimeEvalObservedGoal input (AssemblyConcrete.runtimeCollect current heap next) limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment root (firstEvents++secondEvents) := by
  intro before parent invariant count actual after actualEvents observed
  obtain ⟨auxiliary,evlisCount,applyCount,gcCount,gcEntry,gcEvents,cost,eventOrder,gcTail,gcPre,gcRep,
      currentInvariant,dispatchPost⟩ := runtime_eval_application_observed_apply_return parent invariant
    cell notQuote notCond evlisRun applyRun evlisIH applyIH observed
  have dispatchParent := runtime_application_call_pre_of_dispatch parent dispatchPost
  have dispatchSp := dispatchPost.frame.registers .sp (by decide) (by decide) (by decide)
  obtain ⟨gcReserve,certificate,within⟩ := fits
  obtain ⟨v,value,equal⟩ := certificate
  have localBudget : 4*(v.depth+1)≤policy.gcReserve current result := by
    rw [←equal]
    exact within
  have bounds := AssemblyConcrete.application_stack_reserve_bounds policy current result evlisReserve applyReserve
  have covered : 4+4*(v.depth+1)≤
      AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve :=
    Nat.le_trans (Nat.add_le_add_left localBudget 4) bounds.2.2.2
  have floor := runtime_stack_room_prefix_floor dispatchParent.room (used := 8) (by omega)
  have firstNat : ((evalCondRun auxiliary before).regs .sp-2).toNat=
      ((evalCondRun auxiliary before).regs .sp).toNat-2 :=
    word_decrement_toNat ((evalCondRun auxiliary before).regs .sp) 2 (by have lower := floor.1; omega)
  have secondNat : ((evalCondRun auxiliary before).regs .sp-2-2).toNat=
      ((evalCondRun auxiliary before).regs .sp-2).toNat-2 :=
    word_decrement_toNat ((evalCondRun auxiliary before).regs .sp-2) 2
      (by rw [firstNat]; have lower := floor.1; omega)
  have gcStack : (gcEntry.regs .sp).toNat=((evalCondRun auxiliary before).regs .sp).toNat-4 := by
    rw [gcPre.stack,secondNat,firstNat]
    omega
  have actualLower : 512+4*(v.depth+1)≤(gcEntry.regs .sp).toNat := by
    rw [gcStack]
    exact AssemblyConcrete.stack_reserve_child_lower covered dispatchParent.room.lower
  have actualSpare : limit+1≤(gcEntry.regs .sp).toNat-4*(v.depth+1) := by
    rw [gcStack]
    exact AssemblyConcrete.stack_reserve_child_frontier covered dispatchParent.room.lower dispatchParent.room.spare
  have actualUpper : (gcEntry.regs .sp).toNat+5<32768 := by
    rw [gcStack]
    have upper := dispatchParent.room.upper
    have lower := floor.1
    omega
  have currentAtomic : current.eval.atomicFields=input.eval.atomicFields :=
    (AssemblyConcrete.apply_atomic_fields applyRun).trans (AssemblyConcrete.evlis_atomic_fields evlisRun)
  have initialAtomic := runtime_rep_atomic_below parent.representation.runtime
  have fields : ∀ symbol car cdr, current.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<current.finish+1 ∧ OldPtr input.eval.data.next car ∧ OldPtr input.eval.data.next cdr := by
    intro symbol car cdr found
    have byteBound := currentInvariant.fieldsBefore symbol car cdr found
    have original : input.eval.atomicFields symbol=some (car,cdr) := by
      rw [←currentAtomic]
      exact found
    have old := initialAtomic symbol car cdr original
    exact ⟨by omega,old.1,old.2⟩
  have gcObserved : BiosExecutionUntil
      (fun machine => ((evalCondRun auxiliary before).regs .sp).toNat<(machine.regs .sp).toNat)
      gcCount gcEntry actual current.eval.world after gcEvents := by
    simpa only [dispatchSp] using gcTail
  obtain ⟨post,represented,gcCost,worldSame,eventsSame,gcCpu,gcBios⟩ :=
    eval_runtime_application_gc_car_first_observed_spare profile gcPre gcRep currentInvariant.valid value
      dispatchParent.cs dispatchParent.ss dispatchParent.es dispatchParent.bx dispatchParent.direction
      floor.1 actualLower actualUpper (capacity v value) fields actualSpare gcObserved
  have originalPost := eval_application_entry_post_compose dispatchPost post parent.room.upper
  rw [eventsSame,List.append_nil] at eventOrder
  exact ⟨originalPost,represented,eventOrder,worldSame,bios_until_steps observed,bios_until_raw observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_eval_application_observed_goal_of_callees
