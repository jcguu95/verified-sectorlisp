import SectorLisp.X86.AdmittedEvlisTwoChildStageKernelCheck
import SectorLisp.X86.AdmittedEvlisConsKernelCheck
import SectorLisp.X86.EvlisRuntimeSpareBios
import SectorLisp.X86.EvlisProcedureCompose
import SectorLisp.X86.EvlisDispatchFrames

namespace SectorLisp.X86.FirmwareAdmittedEvlisConsGoalThinDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Host supplies genuine twoChild69
   and A's actual Cons7 producer. The original semantic runs/resources and
   two uniform FirstReturn IHs are retained; no child success oracle is added. -/
theorem admitted_runtime_evlis_cons_original_first_return_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle final : AssemblyConcrete.RuntimeEvalState} {limit headReserve tailReserve : Nat}
    {items head tail environment value tailValues : Ptr} {firstEvents secondEvents : List BiosEvent}
    (nonNil : items≠.atom 0) (itemsCell : AssemblyLisp.fetch input.eval items=some (head,tail))
    (headRun : AssemblyConcrete.Eval readerContext printContext input head environment middle value firstEvents)
    (tailRun : AssemblyConcrete.Evlis readerContext printContext middle tail environment final tailValues secondEvents)
    (capacity : final.eval.data.next+1<8192)
    (headExists : ContextualFirmwareDesignDraft.AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
      input middle limit headReserve head environment value firstEvents)
    (tailExists : ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisFirstReturnGoal Compatible Protected
      middle final limit tailReserve tail environment tailValues secondEvents) :
    ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisFirstReturnGoal Compatible Protected
      input (AssemblyConcrete.runtimeAlloc final value tailValues) limit
      (AssemblyConcrete.evlisStackReserve headReserve tailReserve) items environment
      (.cell final.eval.data.next) (firstEvents++secondEvents) := by
  intro before parent invariant initial
  obtain ⟨headCount,tailCount,headReturned,tailReturned,actualPrefix,headPost,remainderPost,finalRep,compatible,call⟩ :=
    FirmwareAdmittedEvlisTwoChildStageDraft.admitted_evlis_cons_actual_two_child_return_stage
      transport parent invariant initial itemsCell nonNil headRun headExists tailExists
  have bounds := AssemblyConcrete.evlis_stack_reserve_bounds headReserve tailReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  have dispatchFrame := evlis_dispatch_frame false before
  have dispatchSp := congrFun dispatchFrame.registers .sp
  have returnedStack : tailReturned.regs .sp=before.regs .sp-2 := by
    rw [remainderPost.stack,headPost.stack,dispatchSp]
  have returnedNat : (tailReturned.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [returnedStack]
    simpa only [show (BitVec.ofNat 16 2 : Word)=2 from by decide] using
      word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have returnedLower : 512≤(tailReturned.regs .sp).toNat := by
    rw [returnedNat]
    have lower := floor.1
    omega
  have returnedUpper : (tailReturned.regs .sp).toNat+3<32768 := by
    rw [returnedNat]
    have upper := parent.room.upper
    have lower := floor.1
    omega
  have ceiling : (tailReturned.regs .sp).toNat+2=(before.regs .sp).toNat := by
    rw [returnedNat]
    have lower := floor.1
    omega
  have returnedBx : tailReturned.regs .bx=2 := remainderPost.bx.trans (headPost.bx.trans
    ((congrFun dispatchFrame.registers .bx).trans parent.bx))
  have returnedCs : tailReturned.segments .cs=0x7c0 := (congrFun remainderPost.segments .cs).trans
    ((congrFun headPost.segments .cs).trans ((congrFun dispatchFrame.segments .cs).trans parent.cs))
  have returnedSs : tailReturned.segments .ss=0x7c0 := (congrFun remainderPost.segments .ss).trans
    ((congrFun headPost.segments .ss).trans ((congrFun dispatchFrame.segments .ss).trans parent.ss))
  obtain ⟨consUntil,consFull,consArchitecture,consPost⟩ :=
    FirmwareAdmittedEvlisConsDraft.admitted_evlis_cons_seven_first_return
      (Protected := Protected) final.eval.world finalRep.runtime.evaluation
      remainderPost.savedHead remainderPost.resultWord remainderPost.headBound remainderPost.resultBound
      remainderPost.code remainderPost.entry capacity returnedBx returnedCs returnedSs returnedLower returnedUpper
  have sameUntil7 : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      7 tailReturned (evlisCons tailReturned) final.eval.world final.eval.world [] := by
    simpa only [ceiling] using consUntil
  have whole : AdmittedBiosUntil Protected
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      (15+headCount+tailCount) before (evlisCons tailReturned) input.eval.world final.eval.world
      (firstEvents++secondEvents) := by
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.append_nil] using actualPrefix.append_until sameUntil7
  have original := evlis_cons_runtime_spare_bios finalRep remainderPost.savedHead remainderPost.resultWord
    remainderPost.headBound remainderPost.resultBound remainderPost.code remainderPost.entry capacity
    returnedBx returnedCs returnedSs returnedLower returnedUpper
  have dispatchLower : 516≤((evlisDispatch false before).regs .sp).toNat := by
    rw [dispatchSp]
    exact floor.1
  have dispatchUpper : ((evlisDispatch false before).regs .sp).toNat+1<32768 := by
    rw [dispatchSp]
    exact parent.room.upper
  have continuationPost := evlis_nonempty_procedure_post headPost remainderPost consPost dispatchLower dispatchUpper
  have post := evlis_dispatch_post_compose parent.representation.runtime.evaluation parent.code false
    continuationPost parent.room.upper
  have models := admitted_until_actual_models whole
  exact ⟨15+headCount+tailCount,evlisCons tailReturned,final.eval.world,firstEvents++secondEvents,
    whole,post,original.2.2,rfl,rfl,models.2,models.1,admitted_until_compatible_new transport whole initial⟩

end SectorLisp.X86.FirmwareAdmittedEvlisConsGoalThinDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisConsGoalThinDraft.admitted_runtime_evlis_cons_original_first_return_goal
