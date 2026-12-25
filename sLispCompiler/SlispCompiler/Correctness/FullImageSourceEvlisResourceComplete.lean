import SlispCompiler.Correctness.FullImageSourceEvlisDerivationComplete
import SectorLisp.X86.RuntimeResourceBudget

/- Full runtime resource semantics, including local allocation/GC/READ/PRINT
conditions, supplies a bounded source head index without erasing those duties.
Machine adequacy remains the explicit next mutual proof. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000

theorem fullImage_source_evlis_resource_derivation_complete
    {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {input output : AssemblyConcrete.RuntimeEvalState} {items localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {reserve : Nat} {worldBefore worldAfter : SectorLisp.X86.BiosWorld}
    (source : SectorLisp.X86.RuntimeEvlisResourceBudget policy limit input items localEnvironment output result observations reserve)
    (observed : SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter) :
    ∃ rounds, SourceHeadEvlisDerivation
      (fun st expression env out value events => ∃ r, SectorLisp.X86.RuntimeEvalResourceBudget policy limit st expression env out value events r ∧ r≤reserve)
      SectorLisp.X86.readerMachineContext ⟨0,2⟩ input items localEnvironment output result observations worldBefore worldAfter rounds := by
  refine SectorLisp.X86.RuntimeEvlisResourceBudget.rec
    (motive_1 := fun _ _ _ _ _ _ _ _ => True)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      ∀ world after, SectorLisp.X86.observeBiosEvents world events=some after →
        ∃ rounds, SourceHeadEvlisDerivation
          (fun st expression env out value events => ∃ r, SectorLisp.X86.RuntimeEvalResourceBudget policy limit st expression env out value events r ∧ r≤reserve)
          SectorLisp.X86.readerMachineContext ⟨0,2⟩ st arguments environment out result events world after rounds)
    (motive_3 := fun _ _ _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ source worldBefore worldAfter observed
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intro st environment world after observed
    have same : world=after := Option.some.inj observed
    subst after
    exact ⟨0,.nil st environment world⟩
  · intro st st1 st2 arguments expression tail environment value values firstEvents secondEvents headReserve tailReserve
      nonNil cell head tailSource capacity headIH tailIH world after observed
    obtain ⟨middle,headObserved,tailObserved⟩ := fullImage_observe_bios_events_append_split observed
    obtain ⟨rounds,indexedTail⟩ := tailIH middle after tailObserved
    have headLe : headReserve≤AssemblyConcrete.evlisStackReserve headReserve tailReserve := by
      unfold AssemblyConcrete.evlisStackReserve;omega
    have tailLe : tailReserve≤AssemblyConcrete.evlisStackReserve headReserve tailReserve := by
      unfold AssemblyConcrete.evlisStackReserve;omega
    have larger := indexedTail.mono (stronger:=fun st expression env out value events =>
      ∃ r, SectorLisp.X86.RuntimeEvalResourceBudget policy limit st expression env out value events r ∧
        r≤AssemblyConcrete.evlisStackReserve headReserve tailReserve)
      (by intro st expression env out value events admitted;obtain ⟨r,budget,bound⟩ := admitted;exact ⟨r,budget,Nat.le_trans bound tailLe⟩)
    exact ⟨rounds+1,.cons nonNil cell (AssemblyConcrete.eval_stack_budget_erases (SectorLisp.X86.runtime_eval_resource_budget_erases head)) ⟨headReserve,head,headLe⟩ headObserved larger⟩
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial

end SlispCompiler.Correctness
