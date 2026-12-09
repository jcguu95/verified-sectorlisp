import SectorLisp.X86.AdmittedEvlisObservedChildCutsKernelCheck
import SectorLisp.X86.RuntimeEvlisConsFirstReturnRefinement
import SectorLisp.X86.EvlisConsObservedFirstReturn
import SectorLisp.X86.EvlisProcedureCompose
import SectorLisp.X86.EvlisDispatchFrames

namespace SectorLisp.X86.FirmwareAdmittedEvlisGoalThinDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY. Original full contextual Observed goal.
Both uniform child IHs consume their own SAME cuts; only the final pure
Cons7 observed suffix erases forward to its existing full primitive post. -/
theorem admitted_runtime_evlis_cons_original_observed_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle final : AssemblyConcrete.RuntimeEvalState} {limit headReserve tailReserve : Nat}
    {items head tail environment value tailValues : Ptr} {firstEvents secondEvents : List BiosEvent}
    (nonNil : items≠.atom 0) (itemsCell : AssemblyLisp.fetch input.eval items=some (head,tail))
    (headRun : AssemblyConcrete.Eval readerContext printContext input head environment middle value firstEvents)
    (capacity : final.eval.data.next+1<8192)
    (headIH : ContextualFirmwareDesignDraft.AdmittedRuntimeEvalObservedGoal Compatible Protected
      input middle limit headReserve head environment value firstEvents)
    (tailIH : ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisObservedGoal Compatible Protected
      middle final limit tailReserve tail environment tailValues secondEvents) :
    ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisObservedGoal Compatible Protected
      input (AssemblyConcrete.runtimeAlloc final value tailValues) limit
      (AssemblyConcrete.evlisStackReserve headReserve tailReserve) items environment
      (.cell final.eval.data.next) (firstEvents++secondEvents) := by
  intro before parent invariant initial count actual after actualEvents run
  obtain ⟨auxiliary,headCount,headRemainder,headReturned,headTailEvents,headCost,headOrder,
      headFirst,headGuarded,headLast,headPost,headRep,headCompatible,call,dispatchIp⟩ :=
    FirmwareAdmittedEvlisObservedHeadReturnDraft.admitted_evlis_original_observed_head_return
      transport parent invariant initial itemsCell nonNil headIH run
  have frame := evlis_dispatch_frame auxiliary before
  have dispatchSp := congrFun frame.registers .sp
  have middleInvariant := runtime_evlis_head_semantic_invariant parent invariant itemsCell headRun
  have headLastDispatch : AdmittedBiosUntil Protected
      (fun current => ((evlisDispatch auxiliary before).regs .sp).toNat<(current.regs .sp).toNat)
      headRemainder headReturned actual middle.eval.world after headTailEvents := by
    simpa only [dispatchSp] using headLast
  obtain ⟨tailCount,consCount,tailReturned,consEvents,tailCost,tailOrder,tailFirst,tailGuarded,consLast,
      remainderPost,finalRep,tailCompatible⟩ :=
    FirmwareAdmittedEvlisObservedTailReturnDraft.admitted_evlis_original_observed_tail_return
    transport call headRun headPost headRep middleInvariant headCompatible tailIH headLastDispatch
  have bounds := AssemblyConcrete.evlis_stack_reserve_bounds headReserve tailReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  have returnedStack : tailReturned.regs .sp=before.regs .sp-2 := by rw [remainderPost.stack,headPost.stack,dispatchSp]
  have returnedNat : (tailReturned.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [returnedStack]
    simpa only [show (BitVec.ofNat 16 2 : Word)=2 from by decide] using
      word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have returnedLower : 512≤(tailReturned.regs .sp).toNat := by rw [returnedNat]; have lower := floor.1; omega
  have returnedUpper : (tailReturned.regs .sp).toNat+3<32768 := by
    rw [returnedNat]; have upper := parent.room.upper; have lower := floor.1; omega
  have ceiling : (tailReturned.regs .sp).toNat+2=(before.regs .sp).toNat := by rw [returnedNat]; have lower := floor.1; omega
  have consTrace : AdmittedBiosUntil Protected
      (fun current => (tailReturned.regs .sp).toNat+2<(current.regs .sp).toNat)
      consCount tailReturned actual final.eval.world after consEvents := by
    simpa only [ceiling,dispatchSp] using consLast
  have returnedBx : tailReturned.regs .bx=2 := remainderPost.bx.trans (headPost.bx.trans
    ((congrFun frame.registers .bx).trans parent.bx))
  have returnedCs : tailReturned.segments .cs=0x7c0 := (congrFun remainderPost.segments .cs).trans
    ((congrFun headPost.segments .cs).trans ((congrFun frame.segments .cs).trans parent.cs))
  have returnedSs : tailReturned.segments .ss=0x7c0 := (congrFun remainderPost.segments .ss).trans
    ((congrFun headPost.segments .ss).trans ((congrFun frame.segments .ss).trans parent.ss))
  obtain ⟨consCost,same,worldSound,eventSound,consPost,allocatedRep,consCpu,consBios⟩ :=
    evlis_cons_runtime_observed_first_return finalRep remainderPost.savedHead remainderPost.resultWord
      remainderPost.headBound remainderPost.resultBound remainderPost.code remainderPost.entry capacity
      returnedBx returnedCs returnedSs returnedLower returnedUpper (admitted_until_erases consTrace)
  have dispatchLower : 516≤((evlisDispatch auxiliary before).regs .sp).toNat := by rw [dispatchSp]; exact floor.1
  have dispatchUpper : ((evlisDispatch auxiliary before).regs .sp).toNat+1<32768 := by rw [dispatchSp]; exact parent.room.upper
  have continuationPost := evlis_nonempty_procedure_post headPost remainderPost consPost dispatchLower dispatchUpper
  have post := evlis_dispatch_post_compose parent.representation.runtime.evaluation parent.code auxiliary
    continuationPost parent.room.upper
  have eventOrder : actualEvents=firstEvents++secondEvents := by rw [headOrder,tailOrder,eventSound,List.append_nil]
  have compatible := admitted_until_compatible_new transport consTrace tailCompatible
  have models := admitted_until_actual_models run
  exact ⟨post,allocatedRep,eventOrder,worldSound,models.2,models.1,compatible⟩

end SectorLisp.X86.FirmwareAdmittedEvlisGoalThinDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisGoalThinDraft.admitted_runtime_evlis_cons_original_observed_goal
