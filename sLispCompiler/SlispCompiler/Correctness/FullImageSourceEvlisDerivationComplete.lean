import SlispCompiler.Correctness.FullImageSourceHeadEvlisDerivation
import SectorLisp.AssemblyConcreteStackProjection

/- The indexed source Evlis description is complete for full finite Evlis,
including arbitrary child effects and changing BIOS worlds. Its index is
constructed from source semantics, never a machine run. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 1000000

/-- Split the actual successful source observation fold at its intermediate world. -/
theorem fullImage_observe_bios_events_append_split {world out : SectorLisp.X86.BiosWorld}
    {first second : List SectorLisp.X86.BiosEvent}
    (observed : SectorLisp.X86.observeBiosEvents world (first++second)=some out) :
    ∃ middle, SectorLisp.X86.observeBiosEvents world first=some middle ∧
      SectorLisp.X86.observeBiosEvents middle second=some out := by
  induction first generalizing world with
  | nil => exact ⟨world,rfl,by simpa only [List.nil_append] using observed⟩
  | cons event events ih =>
    cases step : SectorLisp.X86.observeBiosEvent world event with
    | none => simp [SectorLisp.X86.observeBiosEvents,step] at observed
    | some next =>
      have tail : SectorLisp.X86.observeBiosEvents next (events++second)=some out := by
        simpa [SectorLisp.X86.observeBiosEvents,step] using observed
      obtain ⟨middle,left,right⟩ := ih tail
      exact ⟨middle,by simpa [SectorLisp.X86.observeBiosEvents,step] using left,right⟩

/-- Every finite full Evlis source derivation has the required round index.
The unrestricted head predicate is discharged by the mutual Eval obligation. -/
theorem fullImage_source_evlis_derivation_complete
    {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {items localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {worldBefore worldAfter : SectorLisp.X86.BiosWorld}
    (source : AssemblyConcrete.Evlis reader printer input items localEnvironment output result observations)
    (observed : SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter) :
    ∃ rounds, SourceHeadEvlisDerivation (fun _ _ _ _ _ _ => True) reader printer
      input items localEnvironment output result observations worldBefore worldAfter rounds := by
  refine AssemblyConcrete.Evlis.rec
    (motive_1 := fun _ _ _ _ _ _ _ => True)
    (motive_2 := fun st arguments environment out result events _ =>
      ∀ world after, SectorLisp.X86.observeBiosEvents world events=some after →
        ∃ rounds, SourceHeadEvlisDerivation (fun _ _ _ _ _ _ => True) reader printer
          st arguments environment out result events world after rounds)
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ _ _ => True)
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
  · intro st st1 st2 arguments expression tail environment value values firstEvents secondEvents
      nonNil cell head tailSource headIH tailIH world after observed
    obtain ⟨middle,headObserved,tailObserved⟩ := fullImage_observe_bios_events_append_split observed
    obtain ⟨rounds,indexedTail⟩ := tailIH middle after tailObserved
    exact ⟨rounds+1,.cons nonNil cell head True.intro headObserved indexedTail⟩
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

/-- Change only the logical source-head predicate; keep all source states,
observations, BIOS worlds and the finite index. -/
theorem SourceHeadEvlisDerivation.mono
    {allowed stronger : AssemblyConcrete.RuntimeEvalState → Ptr → Ptr → AssemblyConcrete.RuntimeEvalState → Ptr → List SectorLisp.X86.BiosEvent → Prop}
    {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {items localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {worldBefore worldAfter : SectorLisp.X86.BiosWorld} {rounds : Nat}
    (source : SourceHeadEvlisDerivation allowed reader printer input items localEnvironment output result observations worldBefore worldAfter rounds)
    (transport : ∀ st expression env out value events, allowed st expression env out value events → stronger st expression env out value events) :
    SourceHeadEvlisDerivation stronger reader printer input items localEnvironment output result observations worldBefore worldAfter rounds := by
  induction source with
  | nil st env world => exact .nil st env world
  | cons nonNil cell head admitted observed tail ih => exact .cons nonNil cell head (transport _ _ _ _ _ _ admitted) observed ih

/-- Full source stack budgets construct indexed Evlis with head budgets
bounded by the parent budget. The predicate is a non-circular source budget;
it assumes neither an endpoint nor a machine execution. -/
theorem fullImage_source_evlis_budget_derivation_complete
    {policy : AssemblyConcrete.StackPolicy} {reader : AssemblyReader.ReaderContext} {printer : AssemblyPrinter.PrintContext}
    {input output : AssemblyConcrete.RuntimeEvalState} {items localEnvironment result : Ptr}
    {observations : List SectorLisp.X86.BiosEvent} {reserve : Nat} {worldBefore worldAfter : SectorLisp.X86.BiosWorld}
    (source : AssemblyConcrete.EvlisStackBudget policy reader printer input items localEnvironment output result observations reserve)
    (observed : SectorLisp.X86.observeBiosEvents worldBefore observations=some worldAfter) :
    ∃ rounds, SourceHeadEvlisDerivation
      (fun st expression env out value events => ∃ r, AssemblyConcrete.EvalStackBudget policy reader printer st expression env out value events r ∧ r≤reserve)
      reader printer input items localEnvironment output result observations worldBefore worldAfter rounds := by
  refine AssemblyConcrete.EvlisStackBudget.rec
    (motive_1 := fun _ _ _ _ _ _ _ _ => True)
    (motive_2 := fun st arguments environment out result events reserve _ =>
      ∀ world after, SectorLisp.X86.observeBiosEvents world events=some after →
        ∃ rounds, SourceHeadEvlisDerivation
          (fun st expression env out value events => ∃ r, AssemblyConcrete.EvalStackBudget policy reader printer st expression env out value events r ∧ r≤reserve)
          reader printer st arguments environment out result events world after rounds)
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
      nonNil cell head tailSource headIH tailIH world after observed
    obtain ⟨middle,headObserved,tailObserved⟩ := fullImage_observe_bios_events_append_split observed
    obtain ⟨rounds,indexedTail⟩ := tailIH middle after tailObserved
    have headLe : headReserve≤AssemblyConcrete.evlisStackReserve headReserve tailReserve := by
      unfold AssemblyConcrete.evlisStackReserve;omega
    have tailLe : tailReserve≤AssemblyConcrete.evlisStackReserve headReserve tailReserve := by
      unfold AssemblyConcrete.evlisStackReserve;omega
    have larger := indexedTail.mono (stronger:=fun st expression env out value events =>
      ∃ r, AssemblyConcrete.EvalStackBudget policy reader printer st expression env out value events r ∧
        r≤AssemblyConcrete.evlisStackReserve headReserve tailReserve)
      (by intro st expression env out value events admitted;obtain ⟨r,budget,bound⟩ := admitted;exact ⟨r,budget,Nat.le_trans bound tailLe⟩)
    exact ⟨rounds+1,.cons nonNil cell (AssemblyConcrete.eval_stack_budget_erases head) ⟨headReserve,head,headLe⟩ headObserved larger⟩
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
