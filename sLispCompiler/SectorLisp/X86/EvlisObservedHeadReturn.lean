import SectorLisp.X86.EvlisObservedHeadEntry
import SectorLisp.X86.BiosExecutionUntilCut

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Cut the original actual nonempty Evlis trace at head Eval's first caller
return. Its uniform observed IH proves return234 and the saved pre-head tail,
with exact semantic world/events and full spare representation. The original
outer guarded prefix and remainder are preserved. The derived child entry
and actual dispatch frame remain available for the sibling invariant and
tail-call resource proof. The uniform IH remains a mutual-recursion duty. -/
theorem runtime_evlis_observed_head_return {input middle : AssemblyConcrete.RuntimeEvalState}
    {before actual : State} {limit headReserve tailReserve count : Nat}
    {items head tail environment value : Ptr} {firstEvents actualEvents : List BiosEvent} {after : BiosWorld}
    (parent : RuntimeEvlisEntry input before limit (AssemblyConcrete.evlisStackReserve headReserve tailReserve) items environment)
    (invariant : RuntimeRecursiveInvariant input)
    (itemsCell : AssemblyLisp.fetch input.eval items=some (head,tail)) (nonNil : items≠.atom 0)
    (headIH : RuntimeEvalObservedGoal input middle limit headReserve head environment value firstEvents)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual input.eval.world after actualEvents) :
    ∃ auxiliary headCount remaining returned tailEvents,
      count=5+headCount+remaining ∧ actualEvents=firstEvents++tailEvents ∧
      BiosExecutionUntil
        (fun current => ((evlisPrep3 (evlisDispatch auxiliary before)).regs .sp).toNat<(current.regs .sp).toNat)
        headCount (evlisPrep3 (evlisDispatch auxiliary before)) returned input.eval.world middle.eval.world firstEvents ∧
      BiosExecutionPrefix
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        headCount (evlisPrep3 (evlisDispatch auxiliary before)) returned input.eval.world middle.eval.world firstEvents ∧
      BiosExecutionUntil
        (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        remaining returned actual middle.eval.world after tailEvents ∧
      EvlisHeadReturnPost input.eval middle.eval (evlisDispatch auxiliary before) returned tail value ∧
      RuntimeSpareRep middle returned limit ∧
      RuntimeEvalEntry input (evlisPrep3 (evlisDispatch auxiliary before)) limit headReserve head environment ∧
      EvlisControlFrame before (evlisDispatch auxiliary before) ∧ (evlisDispatch auxiliary before).ip=227 := by
  obtain ⟨auxiliary,suffixCount,prefixCost,suffix,setup,childEntry,dispatchIp⟩ :=
    runtime_evlis_observed_head_entry parent itemsCell nonNil (Nat.le_refl _)
      (fun current below crossed => by omega) observed
  have frame := evlis_dispatch_frame auxiliary before
  have dispatchSp := congrFun frame.registers .sp
  have bounds := AssemblyConcrete.evlis_stack_reserve_bounds headReserve tailReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  have dispatchLower : 516≤((evlisDispatch auxiliary before).regs .sp).toNat := by rw [dispatchSp]; exact floor.1
  have dispatchUpper : ((evlisDispatch auxiliary before).regs .sp).toNat+1<32768 := by rw [dispatchSp]; exact parent.room.upper
  have firstNat : ((evlisDispatch auxiliary before).regs .sp-2).toNat=
      ((evlisDispatch auxiliary before).regs .sp).toNat-2 :=
    word_decrement_toNat ((evlisDispatch auxiliary before).regs .sp) 2 (by omega)
  have secondNat : ((evlisDispatch auxiliary before).regs .sp-2-2).toNat=
      ((evlisDispatch auxiliary before).regs .sp-2).toNat-2 :=
    word_decrement_toNat ((evlisDispatch auxiliary before).regs .sp-2) 2 (by rw [firstNat]; omega)
  have calledNat : ((evlisPrep3 (evlisDispatch auxiliary before)).regs .sp).toNat=(before.regs .sp).toNat-4 := by
    rw [setup.stack,secondNat,firstNat,dispatchSp]
    omega
  have endpoint : ((evlisPrep3 (evlisDispatch auxiliary before)).regs .sp).toNat<(actual.regs .sp).toNat := by
    have crossed := bios_until_stopped observed
    rw [calledNat]
    omega
  obtain ⟨headCount,remaining,returned,next,prefixEvents,tailEvents,cost,eventOrder,first,guarded,last⟩ :=
    bios_until_first_cut
      (cut := fun current => ((evlisPrep3 (evlisDispatch auxiliary before)).regs .sp).toNat<(current.regs .sp).toNat)
      suffix endpoint
  obtain ⟨callee,represented,eventSound,worldSound,actualCpu,actualBios⟩ :=
    headIH (evlisPrep3 (evlisDispatch auxiliary before)) childEntry invariant headCount returned next prefixEvents first
  have returnedPost := evlis_head_return_bridge setup callee dispatchIp
    ((congrFun frame.segments .ss).trans parent.ss) dispatchLower dispatchUpper
  rw [eventSound,worldSound] at first guarded
  rw [worldSound] at last
  rw [eventSound] at eventOrder
  exact ⟨auxiliary,headCount,remaining,returned,tailEvents,by omega,eventOrder,first,guarded,last,
    returnedPost,represented,childEntry,frame,dispatchIp⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_evlis_observed_head_return
