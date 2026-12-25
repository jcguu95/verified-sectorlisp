import SectorLisp.AssemblyConcreteAtomicFrame
import SectorLisp.X86.EvconRuntimeSpareBios

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Full concrete selected Evcon composition derives the post-predicate
atomic stack separation from finite Eval semantics. Current clause/body reads
and genuine predicate/body machine IHs remain explicit, with exact BIOS events. -/
theorem evcon_concrete_runtime_selected_bios_of_callees {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle output : RuntimeEvalState} {before : State} {limit : Nat}
    {clauses clause initialRest test payload environment predicate currentClause currentRest ignored bodyTail body bodyRest result : Ptr}
    {firstEvents secondEvents : List BiosEvent}
    (rep : RuntimeSpareRep input before limit)
    (clausesCell : AssemblyLisp.fetch input.eval clauses=some (clause,initialRest))
    (clauseCell : AssemblyLisp.fetch input.eval clause=some (test,payload))
    (clausesWord : before.regs .di=encodePtr clauses) (environmentWord : before.regs .dx=encodePtr environment)
    (loaded : RuntimeCodeLoaded before) (entry : before.ip=390) (bx : before.regs .bx=2)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (inputAtomicBelow : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-4)
    (floor : limit<(before.regs .sp).toNat-4)
    (predicateEval : AssemblyConcrete.Eval readerContext printContext input test environment middle predicate firstEvents)
    (nonNil : predicate≠.atom 0)
    (currentClauses : AssemblyLisp.fetch middle.eval clauses=some (currentClause,currentRest))
    (currentTail : AssemblyLisp.fetch middle.eval currentClause=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch middle.eval bodyTail=some (body,bodyRest))
    (bodyEval : AssemblyConcrete.Eval readerContext printContext middle body environment output result secondEvents)
    (predicateMachine : ∀ predicateEntry : State,
      EvconPredicatePre input.eval before predicateEntry clauses test → RuntimeSpareRep input predicateEntry limit →
      ∃ predicateSteps returned, BiosExecution predicateSteps predicateEntry returned input.eval.world middle.eval.world firstEvents ∧
        EvalProcedurePost input.eval middle.eval predicateEntry returned predicate ∧ RuntimeSpareRep middle returned limit)
    (bodyMachine : ∀ returned bodyEntry : State,
      EvconPredicateReturnPost input.eval middle.eval before returned clauses predicate →
      EvconBodyContinuationPost middle.eval returned bodyEntry currentClause bodyTail body → RuntimeSpareRep middle bodyEntry limit →
      ∃ bodySteps out, BiosExecution bodySteps bodyEntry out middle.eval.world output.eval.world secondEvents ∧
        EvalProcedurePost middle.eval output.eval bodyEntry out result ∧ RuntimeSpareRep output out limit) :
    ∃ predicateSteps bodySteps out, BiosExecution (4+(predicateSteps+(7+bodySteps))) before out
        input.eval.world output.eval.world (firstEvents++secondEvents) ∧
      EvalProcedurePost input.eval output.eval before out result ∧ RuntimeSpareRep output out limit ∧
      AssemblyConcrete.Evcon readerContext printContext input clauses environment output result (firstEvents++secondEvents) := by
  have middleBelow := AssemblyConcrete.eval_atomic_stack_floor predicateEval inputAtomicBelow
  exact evcon_runtime_selected_bios_of_callees rep clausesCell clauseCell clausesWord environmentWord loaded entry bx cs ss
    lower upper inputAtomicBelow middleBelow floor predicateEval nonNil currentClauses currentTail currentBody bodyEval
    predicateMachine bodyMachine

end SectorLisp.X86

#print axioms SectorLisp.X86.evcon_concrete_runtime_selected_bios_of_callees
