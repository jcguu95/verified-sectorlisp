import SectorLisp.X86.AdmittedEvlisConsOriginalGoalsKernelCheck
import SectorLisp.X86.RuntimeResourceBudget

namespace SectorLisp.X86.FirmwareAdmittedEvlisResourceDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft

/- NONIMPORT / SOURCE_ONLY / UNCOMPILED. Exactly the original resource.cons
   constructor. Child semantics only erase forward from their finite budgets;
   two original uniform contextual goal pairs remain recursor obligations. -/
theorem compatible_runtime_evlis_resource_cons_original_goals
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy}
    {input middle final : AssemblyConcrete.RuntimeEvalState} {limit headReserve tailReserve : Nat}
    {items head savedTail environment value values : Ptr} {firstEvents secondEvents : List BiosEvent}
    (nonNil : items≠.atom 0)
    (itemsCell : AssemblyLisp.fetch input.eval items=some (head,savedTail))
    (headBudget : RuntimeEvalResourceBudget policy limit input head environment
      middle value firstEvents headReserve)
    (tailBudget : RuntimeEvlisResourceBudget policy limit middle savedTail environment
      final values secondEvents tailReserve)
    (capacity : final.eval.data.next+1<8192)
    (headIH : ContextualFirmwareDesignDraft.AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
        input middle limit headReserve head environment value firstEvents ∧
      ContextualFirmwareDesignDraft.AdmittedRuntimeEvalObservedGoal Compatible Protected
        input middle limit headReserve head environment value firstEvents)
    (tailIH : ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisFirstReturnGoal Compatible Protected
        middle final limit tailReserve savedTail environment values secondEvents ∧
      ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisObservedGoal Compatible Protected
        middle final limit tailReserve savedTail environment values secondEvents) :
    ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisFirstReturnGoal Compatible Protected
      input (AssemblyConcrete.runtimeAlloc final value values) limit
      (AssemblyConcrete.evlisStackReserve headReserve tailReserve) items environment
      (.cell final.eval.data.next) (firstEvents++secondEvents) ∧
    ContextualFirmwareDesignDraft.AdmittedRuntimeEvlisObservedGoal Compatible Protected
      input (AssemblyConcrete.runtimeAlloc final value values) limit
      (AssemblyConcrete.evlisStackReserve headReserve tailReserve) items environment
      (.cell final.eval.data.next) (firstEvents++secondEvents) := by
  exact FirmwareAdmittedEvlisConsPairDraft.admitted_runtime_evlis_cons_original_goal_pair
    transport nonNil itemsCell (runtime_eval_resource_budget_semantics headBudget)
    (runtime_evlis_resource_budget_semantics tailBudget) capacity headIH tailIH

end SectorLisp.X86.FirmwareAdmittedEvlisResourceDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvlisResourceDraft.compatible_runtime_evlis_resource_cons_original_goals
