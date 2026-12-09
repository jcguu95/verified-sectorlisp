import SectorLisp.X86.AdmittedEvlisConsFirstReturnKernelCheck
import SectorLisp.X86.AdmittedEvlisConsObservedKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEvlisConsPairDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Exact original contextual pair;
   both original uniform child pairs and finite semantic runs remain explicit. -/
theorem admitted_runtime_evlis_cons_original_goal_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle final : AssemblyConcrete.RuntimeEvalState} {limit headReserve tailReserve : Nat}
    {items head tail environment value tailValues : Ptr} {firstEvents secondEvents : List BiosEvent}
    (nonNil : items≠.atom 0) (itemsCell : AssemblyLisp.fetch input.eval items=some (head,tail))
    (headRun : AssemblyConcrete.Eval readerContext printContext input head environment middle value firstEvents)
    (tailRun : AssemblyConcrete.Evlis readerContext printContext middle tail environment final tailValues secondEvents)
    (capacity : final.eval.data.next+1<8192)
    (headIH : ContextualFirmwareDesignDraft.AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
      input middle limit headReserve head environment value firstEvents ∧
      ContextualFirmwareDesignDraft.AdmittedRuntimeEvalObservedGoal Compatible Protected
        input middle limit headReserve head environment value firstEvents)
    (tailIH : ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisFirstReturnGoal Compatible Protected
      middle final limit tailReserve tail environment tailValues secondEvents ∧
      ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisObservedGoal Compatible Protected
        middle final limit tailReserve tail environment tailValues secondEvents) :
    ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisFirstReturnGoal Compatible Protected
      input (AssemblyConcrete.runtimeAlloc final value tailValues) limit
      (AssemblyConcrete.evlisStackReserve headReserve tailReserve) items environment
      (.cell final.eval.data.next) (firstEvents++secondEvents) ∧
    ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisObservedGoal Compatible Protected
      input (AssemblyConcrete.runtimeAlloc final value tailValues) limit
      (AssemblyConcrete.evlisStackReserve headReserve tailReserve) items environment
      (.cell final.eval.data.next) (firstEvents++secondEvents) := by
  exact ⟨FirmwareAdmittedEvlisConsGoalThinDraft.admitted_runtime_evlis_cons_original_first_return_goal
      transport nonNil itemsCell headRun tailRun capacity headIH.1 tailIH.1,
    FirmwareAdmittedEvlisGoalThinDraft.admitted_runtime_evlis_cons_original_observed_goal
      transport nonNil itemsCell headRun capacity headIH.2 tailIH.2⟩

end SectorLisp.X86.FirmwareAdmittedEvlisConsPairDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisConsPairDraft.admitted_runtime_evlis_cons_original_goal_pair
