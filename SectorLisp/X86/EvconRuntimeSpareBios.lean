import SectorLisp.AssemblyConcreteEval
import SectorLisp.X86.EvconRuntimeLowerFrames
import SectorLisp.X86.EvconBiosBranches
import SectorLisp.X86.EvconProcedureCompose

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- The actual predicate prefix derives its complete typed Eval409 entry
and full runtime/spare representation, before any recursive result is used. -/
theorem evcon_predicate_runtime_spare_bios {semantic : RuntimeEvalState} {before : State} {limit : Nat}
    {clauses clause rest test payload : Ptr} (rep : RuntimeSpareRep semantic before limit)
    (clausesCell : AssemblyLisp.fetch semantic.eval clauses=some (clause,rest))
    (clauseCell : AssemblyLisp.fetch semantic.eval clause=some (test,payload))
    (clausesWord : before.regs .di=encodePtr clauses) (loaded : RuntimeCodeLoaded before) (entry : before.ip=390)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat-4)
    (floor : limit<(before.regs .sp).toNat-4) :
    BiosExecution 4 before (evconPrep4 before) semantic.eval.world semantic.eval.world [] ∧
      EvconPredicatePre semantic.eval before (evconPrep4 before) clauses test ∧
      RuntimeSpareRep semantic (evconPrep4 before) limit ∧
      (∀ actual, ArchitectureCore.Steps 4 before actual →
        EvconPredicatePre semantic.eval before actual clauses test ∧ RuntimeSpareRep semantic actual limit) := by
  have setup := evcon_predicate_entry rep.runtime.evaluation clausesCell clauseCell clausesWord loaded entry cs ss lower upper atomicBelow
  have prep := evcon_prep_execution rep.runtime.evaluation.heap loaded entry cs ss lower upper
  have frame := evcon_prep_runtime_lower_frame entry rep.runtime.evaluation.heap.ds ss lower upper rep.spare.bounded floor
  have represented := runtime_lower_frame_rep (output := semantic) rep setup.2.1.representation rfl rfl frame
  exact ⟨bios_execution_base_steps (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift prep.1)) semantic.eval.world,
    setup.2.1,represented,fun actual observed => by
      rw [prep.2.2.2.2.2 actual observed]
      exact ⟨setup.2.1,represented⟩⟩

/-- The selected seven actual instructions read the current clause/body and
preserve the complete runtime interval. The output spare post follows from
the actual one-word store and readonly EvCadr, not a body-entry RAM premise. -/
theorem evcon_selected_runtime_spare_bios {semantic : RuntimeEvalState} {before : State} {limit : Nat}
    {predicate clauses currentClause currentRest ignored bodyTail body rest : Ptr}
    (rep : RuntimeSpareRep semantic before limit)
    (predicateWord : before.regs .ax=encodePtr predicate) (predicateBound : PtrInHeap semantic.eval.data.next predicate)
    (nonNil : predicate≠.atom 0)
    (savedClauses : loadWord before .ss (before.regs .sp)=encodePtr clauses)
    (clausesCell : AssemblyLisp.fetch semantic.eval clauses=some (currentClause,currentRest))
    (tailCell : AssemblyLisp.fetch semantic.eval currentClause=some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch semantic.eval bodyTail=some (body,rest))
    (loaded : RuntimeCodeLoaded before) (entry : before.ip=397) (bx : before.regs .bx=2)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat)
    (floor : limit<(before.regs .sp).toNat) (auxiliary : Bool) :
    BiosExecution 7 before (evconSelectedBody (evconReturnDispatch auxiliary before)) semantic.eval.world semantic.eval.world [] ∧
      EvconBodyContinuationPost semantic.eval before (evconSelectedBody (evconReturnDispatch auxiliary before)) currentClause bodyTail body ∧
      RuntimeSpareRep semantic (evconSelectedBody (evconReturnDispatch auxiliary before)) limit := by
  have run := evcon_selected_bios_refines rep.runtime.evaluation predicateWord predicateBound nonNil savedClauses
    clausesCell tailCell bodyCell loaded entry bx cs ss lower upper atomicBelow auxiliary
  have frame := evcon_selected_runtime_lower_frame rep.runtime.evaluation.heap.ds ss lower upper rep.spare.bounded floor auxiliary
  have evaluation := (evcon_body_continuation_contract run.2).1
  exact ⟨run.1,run.2,runtime_lower_frame_rep (output := semantic) rep evaluation rfl rfl frame⟩

/-- The skipped four-instruction path reads the current tail and has a full
readonly frame, so updated names and the entire spare suffix pass to Evcon. -/
theorem evcon_skipped_runtime_spare_bios {semantic : RuntimeEvalState} {before : State} {limit : Nat}
    {clauses ignored tail : Ptr} (rep : RuntimeSpareRep semantic before limit)
    (current : AssemblyLisp.fetch semantic.eval clauses=some (ignored,tail))
    (saved : loadWord before .ss (before.regs .sp)=encodePtr clauses) (nil : before.regs .ax=0)
    (loaded : RuntimeCodeLoaded before) (entry : before.ip=397) (bx : before.regs .bx=2) (auxiliary : Bool) :
    BiosExecution 4 before (evconSkipped auxiliary before) semantic.eval.world semantic.eval.world [] ∧
      EvconSkipPost semantic.eval before (evconSkipped auxiliary before) tail ∧
      RuntimeSpareRep semantic (evconSkipped auxiliary before) limit := by
  have run := evcon_skip_bios_refines rep.runtime.evaluation current saved nil loaded entry bx auxiliary
  exact ⟨run.1,run.2,runtime_spare_readonly_rep rep run.2.representation run.2.memory run.2.segments⟩

/-- The selected full concrete Evcon branch composes its genuine predicate
and body Eval IHs with the real prefixes. All post-predicate body fields are
current semantic reads; the original caller and ordered BIOS events remain. -/
theorem evcon_runtime_selected_bios_of_callees {readerContext : AssemblyReader.ReaderContext}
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
    (middleAtomicBelow : ∀ symbol car cdr, middle.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-4)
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
  have setup := evcon_predicate_runtime_spare_bios rep clausesCell clauseCell clausesWord loaded entry cs ss lower upper inputAtomicBelow floor
  obtain ⟨predicateSteps,returned,predicateBios,predicateCallee,predicateRep⟩ := predicateMachine (evconPrep4 before) setup.2.1 setup.2.2.1
  have predicatePost := evcon_predicate_return_bridge setup.2.1 predicateCallee entry ss lower upper
  have stackNat : (returned.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [predicatePost.stack]
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  have returnedLower : 512≤(returned.regs .sp).toNat := by rw [stackNat]; omega
  have returnedUpper : (returned.regs .sp).toNat+3<32768 := by rw [stackNat]; omega
  have returnedFloor : limit<(returned.regs .sp).toNat := by rw [stackNat]; omega
  have returnedAtomic : ∀ symbol car cdr, middle.eval.atomicFields symbol=some (car,cdr) → symbol+3<(returned.regs .sp).toNat := by
    intro symbol car cdr defined
    have below := middleAtomicBelow symbol car cdr defined
    rw [stackNat]
    omega
  have continuation := evcon_selected_runtime_spare_bios predicateRep predicatePost.result predicatePost.resultBound nonNil
    predicatePost.savedClauses currentClauses currentTail currentBody predicatePost.code predicatePost.entry (predicatePost.bx.trans bx)
    ((congrFun predicatePost.segments .cs).trans cs) ((congrFun predicatePost.segments .ss).trans ss)
    returnedLower returnedUpper returnedAtomic returnedFloor false
  obtain ⟨bodySteps,out,bodyBios,bodyPost,outputRep⟩ := bodyMachine returned
    (evconSelectedBody (evconReturnDispatch false returned)) predicatePost continuation.2.1 continuation.2.2
  have combined := bios_execution_append setup.1 (bios_execution_append predicateBios (bios_execution_append continuation.1 bodyBios))
  exact ⟨predicateSteps,bodySteps,out,by simpa only [List.nil_append] using combined,
    evcon_selected_procedure_compose predicatePost continuation.2.1 bodyPost ss (by omega) upper,outputRep,
    AssemblyConcrete.Evcon.selected clausesCell clauseCell predicateEval nonNil currentClauses currentTail currentBody bodyEval⟩

/-- The skipped full concrete branch uses the current tail after predicate
Eval. Actual prefix frames supply both recursive entries and full carried
metadata/spare RAM; the original Evcon caller contract follows from composition. -/
theorem evcon_runtime_skipped_bios_of_callees {readerContext : AssemblyReader.ReaderContext}
    {printContext : AssemblyPrinter.PrintContext} {input middle output : RuntimeEvalState} {before : State} {limit : Nat}
    {clauses clause initialRest test payload environment ignored tail result : Ptr} {firstEvents secondEvents : List BiosEvent}
    (rep : RuntimeSpareRep input before limit)
    (clausesCell : AssemblyLisp.fetch input.eval clauses=some (clause,initialRest))
    (clauseCell : AssemblyLisp.fetch input.eval clause=some (test,payload))
    (clausesWord : before.regs .di=encodePtr clauses) (environmentWord : before.regs .dx=encodePtr environment)
    (loaded : RuntimeCodeLoaded before) (entry : before.ip=390) (bx : before.regs .bx=2)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (inputAtomicBelow : ∀ symbol car cdr, input.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat-4)
    (floor : limit<(before.regs .sp).toNat-4)
    (predicateEval : AssemblyConcrete.Eval readerContext printContext input test environment middle (.atom 0) firstEvents)
    (currentTail : AssemblyLisp.fetch middle.eval clauses=some (ignored,tail))
    (tailEval : AssemblyConcrete.Evcon readerContext printContext middle tail environment output result secondEvents)
    (predicateMachine : ∀ predicateEntry : State,
      EvconPredicatePre input.eval before predicateEntry clauses test → RuntimeSpareRep input predicateEntry limit →
      ∃ predicateSteps returned, BiosExecution predicateSteps predicateEntry returned input.eval.world middle.eval.world firstEvents ∧
        EvalProcedurePost input.eval middle.eval predicateEntry returned (.atom 0) ∧ RuntimeSpareRep middle returned limit)
    (tailMachine : ∀ returned tailEntry : State,
      EvconPredicateReturnPost input.eval middle.eval before returned clauses (.atom 0) →
      EvconSkipPost middle.eval returned tailEntry tail → RuntimeSpareRep middle tailEntry limit →
      ∃ remainderSteps out, BiosExecution remainderSteps tailEntry out middle.eval.world output.eval.world secondEvents ∧
        EvalProcedurePost middle.eval output.eval tailEntry out result ∧ RuntimeSpareRep output out limit) :
    ∃ predicateSteps remainderSteps out, BiosExecution (4+(predicateSteps+(4+remainderSteps))) before out
        input.eval.world output.eval.world (firstEvents++secondEvents) ∧
      EvalProcedurePost input.eval output.eval before out result ∧ RuntimeSpareRep output out limit ∧
      AssemblyConcrete.Evcon readerContext printContext input clauses environment output result (firstEvents++secondEvents) := by
  have setup := evcon_predicate_runtime_spare_bios rep clausesCell clauseCell clausesWord loaded entry cs ss lower upper inputAtomicBelow floor
  obtain ⟨predicateSteps,returned,predicateBios,predicateCallee,predicateRep⟩ := predicateMachine (evconPrep4 before) setup.2.1 setup.2.2.1
  have predicatePost := evcon_predicate_return_bridge setup.2.1 predicateCallee entry ss lower upper
  have nil : returned.regs .ax=0 := by
    change returned.regs .ax=BitVec.ofNat 16 0
    simpa only [encodePtr] using predicatePost.result
  have continuation := evcon_skipped_runtime_spare_bios predicateRep currentTail predicatePost.savedClauses nil
    predicatePost.code predicatePost.entry (predicatePost.bx.trans bx) false
  obtain ⟨remainderSteps,out,tailBios,tailPost,outputRep⟩ := tailMachine returned (evconSkipped false returned)
    predicatePost continuation.2.1 continuation.2.2
  have combined := bios_execution_append setup.1 (bios_execution_append predicateBios (bios_execution_append continuation.1 tailBios))
  exact ⟨predicateSteps,remainderSteps,out,by simpa only [List.nil_append] using combined,
    evcon_skipped_procedure_compose predicatePost continuation.2.1 tailPost upper,outputRep,
    AssemblyConcrete.Evcon.skipped clausesCell clauseCell predicateEval currentTail tailEval⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.evcon_predicate_runtime_spare_bios
#print axioms SectorLisp.X86.evcon_selected_runtime_spare_bios
#print axioms SectorLisp.X86.evcon_skipped_runtime_spare_bios
#print axioms SectorLisp.X86.evcon_runtime_selected_bios_of_callees
#print axioms SectorLisp.X86.evcon_runtime_skipped_bios_of_callees
