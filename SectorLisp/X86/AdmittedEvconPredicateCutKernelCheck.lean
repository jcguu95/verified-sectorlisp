import SectorLisp.X86.AdmittedEvconNativeEntryKernelCheck
import SectorLisp.X86.EvconUniformRuntimeBios
import SectorLisp.X86.AdmittedFullCorePrefixKernelCheck
import SectorLisp.X86.ContextualCpuFrameKernelCheck
import SectorLisp.X86.AdmittedPrefixAppendKernelCheck



namespace SectorLisp.X86.FirmwareAdmittedEvconPredicateCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedFullCpuHeadDraft

/- Cut the original SAME admitted Evcon trace after the actual four-step
prefix and at predicate Eval's first return. The original uniform observed
IH supplies the predicate's full post; every service and outside frame stays
in the prefix and remaining original trace. No raw trace is promoted. -/
theorem admitted_evcon_predicate_original_observed_cut
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input middle : AssemblyConcrete.RuntimeEvalState} {before actual : State}
    {limit predicateReserve continuationReserve count : Nat}
    {clauses clause rest test payload environment predicate : Ptr}
    {firstEvents actualEvents : List BiosEvent} {after : BiosWorld}
    (parent : RuntimeEvconEntry input before limit
      (AssemblyConcrete.evconStackReserve predicateReserve continuationReserve) clauses environment)
    (invariant : RuntimeRecursiveInvariant input)
    (clausesCell : AssemblyLisp.fetch input.eval clauses=some (clause,rest))
    (clauseCell : AssemblyLisp.fetch input.eval clause=some (test,payload))
    (predicateIH : AdmittedRuntimeEvalObservedGoal Compatible Protected
      input middle limit predicateReserve test environment predicate firstEvents)
    (initial : Compatible before input.eval.world)
    (observed : AdmittedBiosUntil Protected
      (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      count before actual input.eval.world after actualEvents) :
    ∃ predicateCount remaining returned tailEvents,
      count=4+predicateCount+remaining ∧ actualEvents=firstEvents++tailEvents ∧
      AdmittedBiosUntil Protected
        (fun machine => ((evconPrep4 before).regs .sp).toNat<(machine.regs .sp).toNat)
        predicateCount (evconPrep4 before) returned input.eval.world middle.eval.world firstEvents ∧
      AdmittedBiosPrefix Protected
        (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
        predicateCount (evconPrep4 before) returned input.eval.world middle.eval.world firstEvents ∧
      AdmittedBiosUntil Protected
        (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
        remaining returned actual middle.eval.world after tailEvents ∧
      EvconPredicateReturnPost input.eval middle.eval before returned clauses predicate ∧
      RuntimeSpareRep middle returned limit ∧ Compatible returned middle.eval.world := by
  obtain ⟨full,actualPrefix,setup,childEntry,childCompatible⟩ :=
    admitted_evcon_predicate_original_entry transport parent clausesCell clauseCell initial
  obtain ⟨suffixCount,prefixCost,suffix⟩ := admitted_full_prefix_suffix full actualPrefix observed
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
    have crossed := bios_until_stopped (admitted_until_erases observed)
    rw [calledNat]
    omega
  obtain ⟨predicateCount,remaining,returned,next,prefixEvents,tailEvents,cost,eventOrder,first,guarded,last⟩ :=
    admitted_until_first_cut
      (childHalt := fun machine => ((evconPrep4 before).regs .sp).toNat<(machine.regs .sp).toNat)
      suffix endpoint
  obtain ⟨callee,represented,eventSound,worldSound,cpu,bios,compatible⟩ :=
    predicateIH (evconPrep4 before) childEntry invariant childCompatible
      predicateCount returned next prefixEvents first
  have returnedPost := evcon_predicate_return_bridge setup callee parent.entry parent.ss floor.1 parent.room.upper
  rw [eventSound,worldSound] at first guarded
  rw [worldSound] at last compatible
  rw [eventSound] at eventOrder
  exact ⟨predicateCount,remaining,returned,tailEvents,by omega,eventOrder,
    first,guarded,last,returnedPost,represented,compatible⟩

end SectorLisp.X86.FirmwareAdmittedEvconPredicateCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvconPredicateCurrentDraft.admitted_evcon_predicate_original_observed_cut
