import SectorLisp.X86.EvconProcedureCompose

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem evcon_procedure_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ArchitectureCore.Steps.succ instruction (ih second)

private theorem evcon_procedure_split {n m : Nat} {before out : State}
    (run : ArchitectureCore.Steps (n+m) before out) :
    ∃ middle, ArchitectureCore.Steps n before middle ∧ ArchitectureCore.Steps m middle out := by
  induction n generalizing before with
  | zero => exact ⟨before,.zero _,by simpa only [Nat.zero_add] using run⟩
  | succ n ih =>
    have normalized : ArchitectureCore.Steps ((n+m)+1) before out := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using run
    cases normalized with
    | succ first tail =>
      obtain ⟨middle,prefixRun,suffixRun⟩ := ih tail
      exact ⟨middle,.succ first prefixRun,suffixRun⟩

/-- Selected Evcon's real entry390, predicate CALL, actual seven-instruction
continuation and body tail transfer. The predicate and body machine hypotheses
are genuine recursive obligations; current fetches are made in the predicate's
output semantic state. Every admitted full trace retains the original caller
post, including all predicate and continuation auxiliary choices. -/
theorem evcon_selected_procedure_of_callees (effects : AssemblyLisp.PrimitiveEffects)
    {input middle output : AssemblyLisp.EvalState} {before : State}
    {clauses clause initialRest test payload environment predicate currentClause currentRest
      ignored bodyTail body bodyRest result : Ptr}
    {firstEvents secondEvents : List BiosEvent} {predicateSteps bodySteps : Nat}
    (rep : EvalMemoryRep input before)
    (clausesCell : AssemblyLisp.fetch input clauses = some (clause,initialRest))
    (clauseCell : AssemblyLisp.fetch input clause = some (test,payload))
    (clausesWord : before.regs .di = encodePtr clauses)
    (environmentWord : before.regs .dx = encodePtr environment)
    (loaded : RuntimeCodeLoaded before) (entry : before.ip = 390) (bx : before.regs .bx = 2)
    (cs : before.segments .cs = 0x7c0) (ss : before.segments .ss = 0x7c0)
    (lower : 516 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1 < 32768)
    (inputAtomicBelow : ∀ symbol car cdr, input.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-4)
    (outputAtomicBelow : ∀ symbol car cdr, middle.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-2)
    (predicateEval : AssemblyLisp.Eval effects input test environment middle predicate firstEvents)
    (nonNil : predicate ≠ .atom 0)
    (currentClauses : AssemblyLisp.fetch middle clauses = some (currentClause,currentRest))
    (currentTail : AssemblyLisp.fetch middle currentClause = some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch middle bodyTail = some (body,bodyRest))
    (bodyEval : AssemblyLisp.Eval effects middle body environment output result secondEvents)
    (predicateMachine : ∀ predicateEntry : State,
      EvconPredicatePre input before predicateEntry clauses test →
      ∃ returned : State, ArchitectureCore.Steps predicateSteps predicateEntry returned ∧
        EvalProcedurePost input middle predicateEntry returned predicate ∧
        (∀ actual, ArchitectureCore.Steps predicateSteps predicateEntry actual →
          EvalProcedurePost input middle predicateEntry actual predicate))
    (bodyMachine : ∀ (returned bodyEntry : State),
      EvconPredicateReturnPost input middle before returned clauses predicate →
      EvconBodyContinuationPost middle returned bodyEntry currentClause bodyTail body →
      ∃ out : State, ArchitectureCore.Steps bodySteps bodyEntry out ∧
        EvalProcedurePost middle output bodyEntry out result ∧
        (∀ actual, ArchitectureCore.Steps bodySteps bodyEntry actual →
          EvalProcedurePost middle output bodyEntry actual result)) :
    ∃ out : State,
      ArchitectureCore.Steps (4+(predicateSteps+(7+bodySteps))) before out ∧
      EvalProcedurePost input output before out result ∧
      AssemblyLisp.Evcon effects input clauses environment output result (firstEvents++secondEvents) ∧
      (∀ actual, ArchitectureCore.Steps (4+(predicateSteps+(7+bodySteps))) before actual →
        EvalProcedurePost input output before actual result) := by
  have setup := evcon_predicate_entry rep clausesCell clauseCell clausesWord loaded entry cs ss lower upper inputAtomicBelow
  have prepExact := evcon_prep_execution rep.heap loaded entry cs ss lower upper
  have remaining : ∀ returned : State,
      EvalProcedurePost input middle (evconPrep4 before) returned predicate →
      ∃ out : State, ArchitectureCore.Steps (7+bodySteps) returned out ∧
        EvalProcedurePost input output before out result ∧
        (∀ actual, ArchitectureCore.Steps (7+bodySteps) returned actual →
          EvalProcedurePost input output before actual result) := by
    intro returned predicateCallee
    have predicatePost := evcon_predicate_return_bridge setup.2.1 predicateCallee entry ss lower upper
    obtain ⟨bodyEntry,continuationTrace,continuationPost,allContinuation⟩ :=
      evcon_predicate_selected_body setup.2.1 predicateCallee nonNil currentClauses currentTail currentBody
        entry bx cs ss lower upper outputAtomicBelow
    obtain ⟨out,bodyTrace,bodyPost,allBody⟩ := bodyMachine returned bodyEntry predicatePost continuationPost
    refine ⟨out,evcon_procedure_append continuationTrace bodyTrace,
      evcon_selected_procedure_compose predicatePost continuationPost bodyPost ss (by omega) upper,?_⟩
    intro actual observed
    obtain ⟨actualBodyEntry,observedContinuation,observedBody⟩ :=
      evcon_procedure_split (n := 7) (m := bodySteps) observed
    have actualContinuation := allContinuation actualBodyEntry observedContinuation
    obtain ⟨_,_,_,allActualBody⟩ := bodyMachine returned actualBodyEntry predicatePost actualContinuation
    exact evcon_selected_procedure_compose predicatePost actualContinuation
      (allActualBody actual observedBody) ss (by omega) upper
  obtain ⟨returned,predicateTrace,predicateCallee,allPredicate⟩ := predicateMachine (evconPrep4 before) setup.2.1
  obtain ⟨out,restTrace,post,allRest⟩ := remaining returned predicateCallee
  have logical : AssemblyLisp.Evcon effects input clauses environment output result (firstEvents++secondEvents) :=
    .selected clausesCell clauseCell predicateEval nonNil currentClauses currentTail currentBody bodyEval
  refine ⟨out,evcon_procedure_append setup.1 (evcon_procedure_append predicateTrace restTrace),post,logical,?_⟩
  intro actual observed
  obtain ⟨actualPredicateEntry,observedPrep,observedContinuation⟩ :=
    evcon_procedure_split (n := 4) (m := predicateSteps+(7+bodySteps)) observed
  have sameEntry := prepExact.2.2.2.2.2 actualPredicateEntry observedPrep
  subst actualPredicateEntry
  obtain ⟨actualReturned,observedPredicate,observedRest⟩ :=
    evcon_procedure_split (n := predicateSteps) (m := 7+bodySteps) observedContinuation
  obtain ⟨_,_,_,allActualRest⟩ := remaining actualReturned (allPredicate actualReturned observedPredicate)
  exact allActualRest actual observedRest

/-- Skipped Evcon's real predicate CALL and four-instruction NIL continuation
feed recursive Evcon at390. The tail is fetched from the current output heap.
Both recursive machine hypotheses remain explicit; no semantic derivation is
used as an assumed machine result. The full overhead is eight instructions. -/
theorem evcon_skipped_procedure_of_callees (effects : AssemblyLisp.PrimitiveEffects)
    {input middle output : AssemblyLisp.EvalState} {before : State}
    {clauses clause initialRest test payload environment ignored tail result : Ptr}
    {firstEvents secondEvents : List BiosEvent} {predicateSteps remainderSteps : Nat}
    (rep : EvalMemoryRep input before)
    (clausesCell : AssemblyLisp.fetch input clauses = some (clause,initialRest))
    (clauseCell : AssemblyLisp.fetch input clause = some (test,payload))
    (clausesWord : before.regs .di = encodePtr clauses)
    (environmentWord : before.regs .dx = encodePtr environment)
    (loaded : RuntimeCodeLoaded before) (entry : before.ip = 390) (bx : before.regs .bx = 2)
    (cs : before.segments .cs = 0x7c0) (ss : before.segments .ss = 0x7c0)
    (lower : 516 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1 < 32768)
    (inputAtomicBelow : ∀ symbol car cdr, input.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-4)
    (predicateEval : AssemblyLisp.Eval effects input test environment middle (.atom 0) firstEvents)
    (currentTail : AssemblyLisp.fetch middle clauses = some (ignored,tail))
    (tailEval : AssemblyLisp.Evcon effects middle tail environment output result secondEvents)
    (predicateMachine : ∀ predicateEntry : State,
      EvconPredicatePre input before predicateEntry clauses test →
      ∃ returned : State, ArchitectureCore.Steps predicateSteps predicateEntry returned ∧
        EvalProcedurePost input middle predicateEntry returned (.atom 0) ∧
        (∀ actual, ArchitectureCore.Steps predicateSteps predicateEntry actual →
          EvalProcedurePost input middle predicateEntry actual (.atom 0)))
    (tailMachine : ∀ (returned tailEntry : State),
      EvconPredicateReturnPost input middle before returned clauses (.atom 0) →
      EvconSkipPost middle returned tailEntry tail →
      ∃ out : State, ArchitectureCore.Steps remainderSteps tailEntry out ∧
        EvalProcedurePost middle output tailEntry out result ∧
        (∀ actual, ArchitectureCore.Steps remainderSteps tailEntry actual →
          EvalProcedurePost middle output tailEntry actual result)) :
    ∃ out : State,
      ArchitectureCore.Steps (4+(predicateSteps+(4+remainderSteps))) before out ∧
      EvalProcedurePost input output before out result ∧
      AssemblyLisp.Evcon effects input clauses environment output result (firstEvents++secondEvents) ∧
      (∀ actual, ArchitectureCore.Steps (4+(predicateSteps+(4+remainderSteps))) before actual →
        EvalProcedurePost input output before actual result) := by
  have setup := evcon_predicate_entry rep clausesCell clauseCell clausesWord loaded entry cs ss lower upper inputAtomicBelow
  have prepExact := evcon_prep_execution rep.heap loaded entry cs ss lower upper
  have remaining : ∀ returned : State,
      EvalProcedurePost input middle (evconPrep4 before) returned (.atom 0) →
      ∃ out : State, ArchitectureCore.Steps (4+remainderSteps) returned out ∧
        EvalProcedurePost input output before out result ∧
        (∀ actual, ArchitectureCore.Steps (4+remainderSteps) returned actual →
          EvalProcedurePost input output before actual result) := by
    intro returned predicateCallee
    have predicatePost := evcon_predicate_return_bridge setup.2.1 predicateCallee entry ss lower upper
    obtain ⟨tailEntry,continuationTrace,continuationPost,allContinuation⟩ :=
      evcon_predicate_nil_skip setup.2.1 predicateCallee currentTail entry bx ss lower upper
    obtain ⟨out,tailTrace,tailPost,allTail⟩ := tailMachine returned tailEntry predicatePost continuationPost
    refine ⟨out,evcon_procedure_append continuationTrace tailTrace,
      evcon_skipped_procedure_compose predicatePost continuationPost tailPost upper,?_⟩
    intro actual observed
    obtain ⟨actualTailEntry,observedContinuation,observedTail⟩ :=
      evcon_procedure_split (n := 4) (m := remainderSteps) observed
    have actualContinuation := allContinuation actualTailEntry observedContinuation
    obtain ⟨_,_,_,allActualTail⟩ := tailMachine returned actualTailEntry predicatePost actualContinuation
    exact evcon_skipped_procedure_compose predicatePost actualContinuation
      (allActualTail actual observedTail) upper
  obtain ⟨returned,predicateTrace,predicateCallee,allPredicate⟩ := predicateMachine (evconPrep4 before) setup.2.1
  obtain ⟨out,restTrace,post,allRest⟩ := remaining returned predicateCallee
  have logical : AssemblyLisp.Evcon effects input clauses environment output result (firstEvents++secondEvents) :=
    .skipped clausesCell clauseCell predicateEval currentTail tailEval
  refine ⟨out,evcon_procedure_append setup.1 (evcon_procedure_append predicateTrace restTrace),post,logical,?_⟩
  intro actual observed
  obtain ⟨actualPredicateEntry,observedPrep,observedContinuation⟩ :=
    evcon_procedure_split (n := 4) (m := predicateSteps+(4+remainderSteps)) observed
  have sameEntry := prepExact.2.2.2.2.2 actualPredicateEntry observedPrep
  subst actualPredicateEntry
  obtain ⟨actualReturned,observedPredicate,observedRest⟩ :=
    evcon_procedure_split (n := predicateSteps) (m := 4+remainderSteps) observedContinuation
  obtain ⟨_,_,_,allActualRest⟩ := remaining actualReturned (allPredicate actualReturned observedPredicate)
  exact allActualRest actual observedRest

end SectorLisp.X86

#print axioms SectorLisp.X86.evcon_selected_procedure_of_callees
#print axioms SectorLisp.X86.evcon_skipped_procedure_of_callees
