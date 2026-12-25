import SectorLisp.X86.EvconObservedPredicateEntry
import SectorLisp.X86.BiosExecutionUntilCut
import SectorLisp.X86.RuntimeObservedGoals

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Split the original actual Evcon trace at predicate Eval's first caller
return. The uniform Eval observed IH supplies the complete predicate post,
world and event prefix. The remaining original Evcon trace is retained; its
continuation endpoint and count are never supplied as an oracle. The Eval IH
remains an obligation of the eventual mutual semantic recursor. -/
theorem runtime_evcon_observed_predicate_return {input middle : AssemblyConcrete.RuntimeEvalState}
    {before actual : State} {limit predicateReserve continuationReserve count : Nat}
    {clauses clause rest test payload environment predicate : Ptr}
    {firstEvents actualEvents : List BiosEvent} {after : BiosWorld}
    (parent : RuntimeEvconEntry input before limit
      (AssemblyConcrete.evconStackReserve predicateReserve continuationReserve) clauses environment)
    (invariant : RuntimeRecursiveInvariant input)
    (clausesCell : AssemblyLisp.fetch input.eval clauses=some (clause,rest))
    (clauseCell : AssemblyLisp.fetch input.eval clause=some (test,payload))
    (predicateIH : RuntimeEvalObservedGoal input middle limit predicateReserve test environment predicate firstEvents)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual input.eval.world after actualEvents) :
    ∃ predicateCount remaining returned tailEvents,
      count=4+predicateCount+remaining ∧ actualEvents=firstEvents++tailEvents ∧
      BiosExecutionUntil
        (fun current => ((evconPrep4 before).regs .sp).toNat<(current.regs .sp).toNat)
        predicateCount (evconPrep4 before) returned input.eval.world middle.eval.world firstEvents ∧
      BiosExecutionPrefix
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        predicateCount (evconPrep4 before) returned input.eval.world middle.eval.world firstEvents ∧
      BiosExecutionUntil
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining returned actual middle.eval.world after tailEvents ∧
      EvconPredicateReturnPost input.eval middle.eval before returned clauses predicate ∧
      RuntimeSpareRep middle returned limit := by
  obtain ⟨suffixCount,prefixCost,suffix,setup,childEntry⟩ :=
    runtime_evcon_observed_predicate_entry parent clausesCell clauseCell (Nat.le_refl _)
      (fun current below crossed => by omega) observed
  have bounds := AssemblyConcrete.evcon_stack_reserve_bounds predicateReserve continuationReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  have firstNat : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have secondNat : (before.regs .sp-2-2).toNat=(before.regs .sp-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2) 2 (by rw [firstNat]; have lower := floor.1; omega)
  have calledNat : ((evconPrep4 before).regs .sp).toNat=(before.regs .sp).toNat-4 := by
    rw [setup.stack,secondNat,firstNat]
    omega
  have endpoint : ((evconPrep4 before).regs .sp).toNat<(actual.regs .sp).toNat := by
    have crossed := bios_until_stopped observed
    rw [calledNat]
    omega
  obtain ⟨predicateCount,remaining,returned,next,prefixEvents,tailEvents,cost,eventOrder,first,guarded,last⟩ :=
    bios_until_first_cut
      (cut := fun current => ((evconPrep4 before).regs .sp).toNat<(current.regs .sp).toNat) suffix endpoint
  obtain ⟨callee,represented,eventSound,worldSound,actualCpu,actualBios⟩ :=
    predicateIH (evconPrep4 before) childEntry invariant predicateCount returned next prefixEvents first
  have returnedPost := evcon_predicate_return_bridge setup callee parent.entry parent.ss floor.1 parent.room.upper
  rw [eventSound,worldSound] at first guarded
  rw [worldSound] at last
  rw [eventSound] at eventOrder
  exact ⟨predicateCount,remaining,returned,tailEvents,by omega,eventOrder,first,guarded,last,returnedPost,represented⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_evcon_observed_predicate_return
