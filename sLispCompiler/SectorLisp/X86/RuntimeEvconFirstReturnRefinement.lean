import SectorLisp.X86.RuntimeEvconSelectedObserved
import SectorLisp.X86.RuntimeEvconSkippedObserved
import SectorLisp.X86.RuntimeCondFirstReturnRefinement

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Internal extraction from a constructed complete execution. The common
observed goal proves the actual first stop's full contract and exact effects,
without rewriting world/events into the CPU-only erasure. -/
private theorem evcon_first_return_from_complete {input output : AssemblyConcrete.RuntimeEvalState}
    {before expected : State} {limit reserve count : Nat} {clauses environment result : Ptr} {events : List BiosEvent}
    (parent : RuntimeEvconEntry input before limit reserve clauses environment)
    (invariant : RuntimeRecursiveInvariant input)
    (observedGoal : RuntimeEvconObservedGoal input output limit reserve clauses environment result events)
    (complete : BiosExecution count before expected input.eval.world output.eval.world events)
    (post : EvalProcedurePost input.eval output.eval before expected result) :
    ∃ (actualCount : Nat) (actual : State),
      BiosExecutionUntil (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
        actualCount before actual input.eval.world output.eval.world events ∧
      EvalProcedurePost input.eval output.eval before actual result ∧ RuntimeSpareRep output actual limit ∧
      ArchitectureCore.Steps actualCount before actual ∧
      BiosExecution actualCount before actual input.eval.world output.eval.world events := by
  have crossed : (before.regs .sp).toNat<(expected.regs .sp).toNat := by
    rw [post.stack]
    change (before.regs .sp).toNat<((before.regs .sp).toNat+2)%65536
    have upper := parent.room.upper
    omega
  obtain ⟨actualCount,actual,next,actualEvents,bound,first,firstCpu,firstBios⟩ :=
    bios_execution_first_stop_exists (halt := fun current : State => (before.regs .sp).toNat<(current.regs .sp).toNat) complete crossed
  obtain ⟨actualPost,actualRep,eventSound,worldSound,actualCpu,actualBios⟩ :=
    observedGoal before parent invariant actualCount actual next actualEvents first
  rw [worldSound,eventSound] at first actualBios
  exact ⟨actualCount,actual,first,actualPost,actualRep,actualCpu,actualBios⟩

/-- Selected Evcon's constructive goal is derived from uniform predicate and
body Eval existence/correctness IHs. The actual prefixes derive both entries,
concrete predicate semantics derives the sibling invariant, and a constructed
complete execution supplies the first operational return. Four uniform IHs
remain duties of the full mutual recursor; no endpoint/count oracle is input. -/
theorem runtime_evcon_selected_first_return_goal_of_callees
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle output : AssemblyConcrete.RuntimeEvalState} {limit predicateReserve bodyReserve : Nat}
    {clauses clause initialRest test payload environment predicate currentClause currentRest ignored bodyTail body bodyRest result : Ptr}
    {firstEvents secondEvents : List BiosEvent}
    (clausesCell : AssemblyLisp.fetch input.eval clauses=some (clause,initialRest))
    (clauseCell : AssemblyLisp.fetch input.eval clause=some (test,payload))
    (predicateRun : AssemblyConcrete.Eval readerContext printContext input test environment middle predicate firstEvents)
    (nonNil : predicate≠.atom 0)
    (currentClauses : AssemblyLisp.fetch middle.eval clauses=some (currentClause,currentRest))
    (currentTail : AssemblyLisp.fetch middle.eval currentClause=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch middle.eval bodyTail=some (body,bodyRest))
    (bodyRun : AssemblyConcrete.Eval readerContext printContext middle body environment output result secondEvents)
    (predicateExists : RuntimeEvalFirstReturnGoal input middle limit predicateReserve test environment predicate firstEvents)
    (predicateObserved : RuntimeEvalObservedGoal input middle limit predicateReserve test environment predicate firstEvents)
    (bodyExists : RuntimeEvalFirstReturnGoal middle output limit bodyReserve body environment result secondEvents)
    (bodyObserved : RuntimeEvalObservedGoal middle output limit bodyReserve body environment result secondEvents) :
    RuntimeEvconFirstReturnGoal input output limit
      (AssemblyConcrete.evconStackReserve predicateReserve bodyReserve) clauses environment result (firstEvents++secondEvents) := by
  intro before parent invariant
  have bounds := AssemblyConcrete.evcon_stack_reserve_bounds predicateReserve bodyReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  have setup := evcon_predicate_runtime_spare_bios parent.representation clausesCell clauseCell
    parent.clausesWord parent.code parent.entry parent.cs parent.ss floor.1 parent.room.upper floor.2.2 floor.2.1
  have predicateEntry := evcon_predicate_post_runtime_call_entry parent.toRuntimeCallPre setup.2.2.1 setup.2.1
  have middleInvariant := runtime_eval_recursive_invariant predicateEntry invariant predicateRun
  have predicateMachine : ∀ child : State, RuntimeEvalEntry input child limit predicateReserve test environment →
      ∃ childCount returned, BiosExecution childCount child returned input.eval.world middle.eval.world firstEvents ∧
        EvalProcedurePost input.eval middle.eval child returned predicate ∧ RuntimeSpareRep middle returned limit := by
    intro child entry
    obtain ⟨childCount,returned,first,post,rep,cpu,bios⟩ := predicateExists child entry invariant
    exact ⟨childCount,returned,bios,post,rep⟩
  have bodyMachine : ∀ child : State, RuntimeEvalEntry middle child limit bodyReserve body environment →
      ∃ childCount returned, BiosExecution childCount child returned middle.eval.world output.eval.world secondEvents ∧
        EvalProcedurePost middle.eval output.eval child returned result ∧ RuntimeSpareRep output returned limit := by
    intro child entry
    obtain ⟨childCount,returned,first,post,rep,cpu,bios⟩ := bodyExists child entry middleInvariant
    exact ⟨childCount,returned,bios,post,rep⟩
  obtain ⟨predicateCount,bodyCount,expected,complete,post,rep,semanticRun⟩ :=
    evcon_uniform_runtime_selected_bios_of_callees parent clausesCell clauseCell predicateRun nonNil
      currentClauses currentTail currentBody bodyRun predicateMachine bodyMachine
  exact evcon_first_return_from_complete parent invariant
    (runtime_evcon_selected_observed_goal_of_callees clausesCell clauseCell predicateRun nonNil
      currentClauses currentTail currentBody predicateObserved bodyObserved) complete post

/-- Skipped Evcon's constructive goal uses the actual current-tail path and
uniform predicate Eval/tail Evcon IHs. Shared initial room plus the complete
predicate semantic invariant supplies both sibling calls. First-stop
extraction and the universal observed theorem recover exact original-caller
post and ordered effects; all four IHs remain mutual-recursion obligations. -/
theorem runtime_evcon_skipped_first_return_goal_of_callees
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle output : AssemblyConcrete.RuntimeEvalState} {limit predicateReserve tailReserve : Nat}
    {clauses clause initialRest test payload environment ignored tail result : Ptr}
    {firstEvents secondEvents : List BiosEvent}
    (clausesCell : AssemblyLisp.fetch input.eval clauses=some (clause,initialRest))
    (clauseCell : AssemblyLisp.fetch input.eval clause=some (test,payload))
    (predicateRun : AssemblyConcrete.Eval readerContext printContext input test environment middle (.atom 0) firstEvents)
    (currentTail : AssemblyLisp.fetch middle.eval clauses=some (ignored,tail))
    (tailRun : AssemblyConcrete.Evcon readerContext printContext middle tail environment output result secondEvents)
    (predicateExists : RuntimeEvalFirstReturnGoal input middle limit predicateReserve test environment (.atom 0) firstEvents)
    (predicateObserved : RuntimeEvalObservedGoal input middle limit predicateReserve test environment (.atom 0) firstEvents)
    (tailExists : RuntimeEvconFirstReturnGoal middle output limit tailReserve tail environment result secondEvents)
    (tailObserved : RuntimeEvconObservedGoal middle output limit tailReserve tail environment result secondEvents) :
    RuntimeEvconFirstReturnGoal input output limit
      (AssemblyConcrete.evconStackReserve predicateReserve tailReserve) clauses environment result (firstEvents++secondEvents) := by
  intro before parent invariant
  have bounds := AssemblyConcrete.evcon_stack_reserve_bounds predicateReserve tailReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  have setup := evcon_predicate_runtime_spare_bios parent.representation clausesCell clauseCell
    parent.clausesWord parent.code parent.entry parent.cs parent.ss floor.1 parent.room.upper floor.2.2 floor.2.1
  have predicateEntry := evcon_predicate_post_runtime_call_entry parent.toRuntimeCallPre setup.2.2.1 setup.2.1
  have middleInvariant := runtime_eval_recursive_invariant predicateEntry invariant predicateRun
  have predicateMachine : ∀ child : State, RuntimeEvalEntry input child limit predicateReserve test environment →
      ∃ childCount returned, BiosExecution childCount child returned input.eval.world middle.eval.world firstEvents ∧
        EvalProcedurePost input.eval middle.eval child returned (.atom 0) ∧ RuntimeSpareRep middle returned limit := by
    intro child entry
    obtain ⟨childCount,returned,first,post,rep,cpu,bios⟩ := predicateExists child entry invariant
    exact ⟨childCount,returned,bios,post,rep⟩
  have tailMachine : ∀ child : State, RuntimeEvconEntry middle child limit tailReserve tail environment →
      ∃ childCount returned, BiosExecution childCount child returned middle.eval.world output.eval.world secondEvents ∧
        EvalProcedurePost middle.eval output.eval child returned result ∧ RuntimeSpareRep output returned limit := by
    intro child entry
    obtain ⟨childCount,returned,first,post,rep,cpu,bios⟩ := tailExists child entry middleInvariant
    exact ⟨childCount,returned,bios,post,rep⟩
  obtain ⟨predicateCount,tailCount,expected,complete,post,rep,semanticRun⟩ :=
    evcon_uniform_runtime_skipped_bios_of_callees parent clausesCell clauseCell predicateRun currentTail tailRun predicateMachine tailMachine
  exact evcon_first_return_from_complete parent invariant
    (runtime_evcon_skipped_observed_goal_of_callees clausesCell clauseCell predicateRun currentTail predicateObserved tailObserved) complete post

end SectorLisp.X86

#print axioms SectorLisp.X86.runtime_evcon_selected_first_return_goal_of_callees
#print axioms SectorLisp.X86.runtime_evcon_skipped_first_return_goal_of_callees
