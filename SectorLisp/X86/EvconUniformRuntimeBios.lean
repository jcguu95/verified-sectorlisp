import SectorLisp.X86.RuntimeTailCallEntry
import SectorLisp.X86.EvconConcreteAtomicSpareBios
import SectorLisp.X86.EvalRuntimeCondBios

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

private theorem evcon_uniform_twos (word : Word) : word-2-2=word-BitVec.ofNat 16 4 := by
  apply BitVec.eq_of_toNat_eq
  have bound := word.isLt
  have two : (2 : Word).toNat = 2 := by decide
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,two]
  omega

/-- Any actual predicate-prefix post supplies uniform Eval409 input; the
real two saved words determine stack room, and actual typed fetches determine
the test. This also accepts a prefix recovered from an observed execution. -/
theorem evcon_predicate_post_runtime_call_entry {semantic : RuntimeEvalState} {before predicateEntry : State}
    {limit predicateReserve continuationReserve : Nat} {clauses test environment : Ptr}
    (parent : RuntimeCallPre semantic before limit (evconStackReserve predicateReserve continuationReserve) environment)
    (rep : RuntimeSpareRep semantic predicateEntry limit)
    (post : EvconPredicatePre semantic.eval before predicateEntry clauses test) :
    RuntimeEvalEntry semantic predicateEntry limit predicateReserve test environment := by
  have stack := post.stack.trans (evcon_uniform_twos (before.regs .sp))
  have room : RuntimeStackRoom semantic predicateEntry limit predicateReserve :=
    runtime_stack_room_child parent.room
      (evcon_stack_reserve_bounds predicateReserve continuationReserve).2.1 stack rfl
  have common := runtime_call_pre_control_frame parent rep room post.code post.segments post.bx
    (congrArg (fun flags => flags.direction) post.flags) post.environment
  exact ⟨common,post.entry,post.predicate,post.predicateBound⟩

/-- The entire chosen Evcon path is composed from uniform predicate/body Eval
machine IHs. Actual posts derive their uniform inputs; initial shared room
supplies local floors, while finite predicate semantics preserve atomic fields.
All body fetches refer to the post-predicate semantic heap. Recursive machine
IHs remain obligations of the eventual mutual correctness proof. -/
theorem evcon_uniform_runtime_selected_bios_of_callees {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle output : RuntimeEvalState}
    {before : State} {limit predicateReserve bodyReserve : Nat}
    {clauses clause initialRest test payload environment predicate currentClause currentRest ignored bodyTail body bodyRest result : Ptr}
    {firstEvents secondEvents : List BiosEvent}
    (parent : RuntimeEvconEntry input before limit (evconStackReserve predicateReserve bodyReserve) clauses environment)
    (clausesCell : AssemblyLisp.fetch input.eval clauses=some (clause,initialRest))
    (clauseCell : AssemblyLisp.fetch input.eval clause=some (test,payload))
    (predicateRun : AssemblyConcrete.Eval readerContext printContext input test environment middle predicate firstEvents)
    (nonNil : predicate≠.atom 0)
    (currentClauses : AssemblyLisp.fetch middle.eval clauses=some (currentClause,currentRest))
    (currentTail : AssemblyLisp.fetch middle.eval currentClause=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch middle.eval bodyTail=some (body,bodyRest))
    (bodyRun : AssemblyConcrete.Eval readerContext printContext middle body environment output result secondEvents)
    (predicateMachine : ∀ predicateEntry : State,
      RuntimeEvalEntry input predicateEntry limit predicateReserve test environment →
      ∃ predicateSteps returned, BiosExecution predicateSteps predicateEntry returned
        input.eval.world middle.eval.world firstEvents ∧
        EvalProcedurePost input.eval middle.eval predicateEntry returned predicate ∧ RuntimeSpareRep middle returned limit)
    (bodyMachine : ∀ bodyEntry : State,
      RuntimeEvalEntry middle bodyEntry limit bodyReserve body environment →
      ∃ bodySteps out, BiosExecution bodySteps bodyEntry out middle.eval.world output.eval.world secondEvents ∧
        EvalProcedurePost middle.eval output.eval bodyEntry out result ∧ RuntimeSpareRep output out limit) :
    ∃ predicateSteps bodySteps out, BiosExecution (4+(predicateSteps+(7+bodySteps))) before out
        input.eval.world output.eval.world (firstEvents++secondEvents) ∧
      EvalProcedurePost input.eval output.eval before out result ∧ RuntimeSpareRep output out limit ∧
      AssemblyConcrete.Evcon readerContext printContext input clauses environment output result (firstEvents++secondEvents) := by
  have bounds := evcon_stack_reserve_bounds predicateReserve bodyReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  apply evcon_concrete_runtime_selected_bios_of_callees parent.representation clausesCell clauseCell
    parent.clausesWord parent.environmentWord parent.code parent.entry parent.bx parent.cs parent.ss
    floor.1 parent.room.upper floor.2.2 floor.2.1 predicateRun nonNil currentClauses currentTail currentBody bodyRun
  · intro predicateEntry actualPost actualRep
    exact predicateMachine predicateEntry
      (evcon_predicate_post_runtime_call_entry parent.toRuntimeCallPre actualRep actualPost)
  · intro returned bodyEntry actualReturn actualBody actualRep
    exact bodyMachine bodyEntry
      (evcon_selected_runtime_call_entry parent.toRuntimeCallPre predicateRun actualRep actualReturn actualBody)

/-- The entire skipped Evcon path is composed from uniform predicate Eval
and remainder Evcon machine IHs. The actual skipped post supplies the current
tail, with post-predicate names/cache/world/spare and original caller SP. -/
theorem evcon_uniform_runtime_skipped_bios_of_callees {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle output : RuntimeEvalState}
    {before : State} {limit predicateReserve tailReserve : Nat}
    {clauses clause initialRest test payload environment ignored tail result : Ptr} {firstEvents secondEvents : List BiosEvent}
    (parent : RuntimeEvconEntry input before limit (evconStackReserve predicateReserve tailReserve) clauses environment)
    (clausesCell : AssemblyLisp.fetch input.eval clauses=some (clause,initialRest))
    (clauseCell : AssemblyLisp.fetch input.eval clause=some (test,payload))
    (predicateRun : AssemblyConcrete.Eval readerContext printContext input test environment middle (.atom 0) firstEvents)
    (currentTail : AssemblyLisp.fetch middle.eval clauses=some (ignored,tail))
    (tailRun : AssemblyConcrete.Evcon readerContext printContext middle tail environment output result secondEvents)
    (predicateMachine : ∀ predicateEntry : State,
      RuntimeEvalEntry input predicateEntry limit predicateReserve test environment →
      ∃ predicateSteps returned, BiosExecution predicateSteps predicateEntry returned
        input.eval.world middle.eval.world firstEvents ∧
        EvalProcedurePost input.eval middle.eval predicateEntry returned (.atom 0) ∧ RuntimeSpareRep middle returned limit)
    (tailMachine : ∀ tailEntry : State,
      RuntimeEvconEntry middle tailEntry limit tailReserve tail environment →
      ∃ remainderSteps out, BiosExecution remainderSteps tailEntry out middle.eval.world output.eval.world secondEvents ∧
        EvalProcedurePost middle.eval output.eval tailEntry out result ∧ RuntimeSpareRep output out limit) :
    ∃ predicateSteps remainderSteps out, BiosExecution (4+(predicateSteps+(4+remainderSteps))) before out
        input.eval.world output.eval.world (firstEvents++secondEvents) ∧
      EvalProcedurePost input.eval output.eval before out result ∧ RuntimeSpareRep output out limit ∧
      AssemblyConcrete.Evcon readerContext printContext input clauses environment output result (firstEvents++secondEvents) := by
  have bounds := evcon_stack_reserve_bounds predicateReserve tailReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  apply evcon_runtime_skipped_bios_of_callees parent.representation clausesCell clauseCell
    parent.clausesWord parent.environmentWord parent.code parent.entry parent.bx parent.cs parent.ss
    floor.1 parent.room.upper floor.2.2 floor.2.1 predicateRun currentTail tailRun
  · intro predicateEntry actualPost actualRep
    exact predicateMachine predicateEntry
      (evcon_predicate_post_runtime_call_entry parent.toRuntimeCallPre actualRep actualPost)
  · intro returned tailEntry actualReturn actualTail actualRep
    exact tailMachine tailEntry
      (evcon_skipped_runtime_call_entry parent.toRuntimeCallPre predicateRun actualRep actualReturn actualTail)

/-- Conditional Eval409 composes the real ten-instruction dispatch and a
uniform Evcon machine IH. Its common entry is derived from the actual COND
post and unchanged tail stack; this adds no caller word or extra GC. -/
theorem eval_uniform_runtime_cond_bios_of_evcon {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input output : RuntimeEvalState}
    {before : State} {limit address evconReserve : Nat} {clauses environment result : Ptr} {events : List BiosEvent}
    (parent : RuntimeEvalEntry input before limit (max 16 evconReserve) (.cell address) environment)
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (.atom 18,clauses))
    (evconRun : AssemblyConcrete.Evcon readerContext printContext input clauses environment output result events)
    (evconMachine : ∀ evconEntry : State,
      RuntimeEvconEntry input evconEntry limit evconReserve clauses environment →
      ∃ evconSteps out, BiosExecution evconSteps evconEntry out input.eval.world output.eval.world events ∧
        EvalProcedurePost input.eval output.eval evconEntry out result ∧ RuntimeSpareRep output out limit) :
    ∃ evconSteps out, BiosExecution (10+evconSteps) before out input.eval.world output.eval.world events ∧
      EvalProcedurePost input.eval output.eval before out result ∧ RuntimeSpareRep output out limit ∧
      AssemblyConcrete.Eval readerContext printContext input (.cell address) environment output result events := by
  apply eval_runtime_cond_bios_of_evcon parent.representation cell parent.expressionWord parent.environmentWord
    parent.direction parent.code parent.entry parent.room.upper evconRun
  intro evconEntry actualPost actualRep _
  exact evconMachine evconEntry (eval_cond_runtime_call_entry parent.toRuntimeCallPre actualRep actualPost)

end SectorLisp.X86

#print axioms SectorLisp.X86.evcon_predicate_post_runtime_call_entry
#print axioms SectorLisp.X86.evcon_uniform_runtime_selected_bios_of_callees
#print axioms SectorLisp.X86.evcon_uniform_runtime_skipped_bios_of_callees
#print axioms SectorLisp.X86.eval_uniform_runtime_cond_bios_of_evcon
