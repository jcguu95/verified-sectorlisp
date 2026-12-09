import SectorLisp.X86.EvconUniformRuntimeBios
import SectorLisp.X86.AdmittedFullCorePrefixKernelCheck
import SectorLisp.X86.ContextualCpuFrameKernelCheck
import SectorLisp.X86.AdmittedPrefixAppendKernelCheck
import SectorLisp.X86.RuntimeResourceBudget
import SectorLisp.X86.EvconRuntimeSpareBios
import SectorLisp.X86.AdmittedChildPrefixKernelCheck
import SectorLisp.X86.AdmittedTokenParentPrefixesKernelCheck
import SectorLisp.X86.AdmittedEvconSelectedFirstKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEvconSelectedObservedCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedEvconSkippedObservedCurrentDraft

theorem admitted_evcon_evcadr_bounded_until {Protected : Address → Prop} {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=404)
    (upper : (before.regs .sp).toNat+3<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : AdmittedBiosUntil Protected halt count before actual world after events) :
    ∃ remaining, count=3+remaining ∧
      AdmittedBiosUntil Protected halt remaining (evCadr3 before) actual world after events := by
  obtain ⟨count1,cost1,frame1,tail1⟩ := FirmwareAdmittedFullCpuHeadDraft.admitted_until_full_cpu_head (evcadr_site_step code .restore entry)
    (excluded _ (by omega)) observed
  change AdmittedBiosUntil Protected halt count1 (evCadr1 before) actual world after events at tail1
  have firstCode : RuntimeCodeLoaded (evCadr1 before) := code
  have firstIp : (evCadr1 before).ip=405 := by
    change before.ip+1=405
    rw [entry]
    rfl
  have firstSp : (evCadr1 before).regs .sp=before.regs .sp+2 := rfl
  have firstNat : ((evCadr1 before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [firstSp]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have capacity := (before.regs .sp).isLt
    omega
  obtain ⟨count2,cost2,frame2,tail2⟩ := FirmwareAdmittedFullCpuHeadDraft.admitted_until_full_cpu_head (evcadr_site_step firstCode .tail firstIp)
    (excluded _ (by rw [firstNat]; exact bounded)) tail1
  change AdmittedBiosUntil Protected halt count2 (evCadr2 before) actual world after events at tail2
  have secondCode : RuntimeCodeLoaded (evCadr2 before) := firstCode
  have secondIp : (evCadr2 before).ip=407 := by
    change before.ip+1+2=407
    rw [entry]
    rfl
  have secondSp : (evCadr2 before).regs .sp=(evCadr1 before).regs .sp := rfl
  obtain ⟨remaining,cost3,frame3,tail3⟩ := FirmwareAdmittedFullCpuHeadDraft.admitted_until_full_cpu_head (evcadr_site_step secondCode .body secondIp)
    (excluded _ (by rw [secondSp,firstNat]; exact bounded)) tail2
  change AdmittedBiosUntil Protected halt remaining (evCadr3 before) actual world after events at tail3
  exact ⟨remaining,by omega,tail3⟩

/-- Actual non-NIL return follows seven decoded instructions through body
Eval409. The predicate's bounded encoding selects402. Real PUSH/POP and
current semantic clause/tail/body reads supply the complete body entry and
spare representation, while the original observed AF and guarded tail stay. -/
theorem admitted_evcon_selected_bounded_until {Protected : Address → Prop} {halt : State → Prop} {ceiling count : Nat}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit : Nat}
    {predicate clauses currentClause currentRest ignored bodyTail body rest : Ptr}
    {world after : BiosWorld} {events : List BiosEvent}
    (rep : RuntimeSpareRep semantic before limit)
    (predicateWord : before.regs .ax=encodePtr predicate) (predicateBound : PtrInHeap semantic.eval.data.next predicate)
    (nonNil : predicate≠.atom 0) (saved : loadWord before .ss (before.regs .sp)=encodePtr clauses)
    (clausesCell : AssemblyLisp.fetch semantic.eval clauses=some (currentClause,currentRest))
    (tailCell : AssemblyLisp.fetch semantic.eval currentClause=some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch semantic.eval bodyTail=some (body,rest))
    (code : RuntimeCodeLoaded before) (entry : before.ip=397) (bx : before.regs .bx=2)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) → symbol+3<(before.regs .sp).toNat)
    (floor : limit<(before.regs .sp).toNat) (bounded : (before.regs .sp).toNat+2≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : AdmittedBiosUntil Protected halt count before actual world after events) :
    ∃ auxiliary remaining, count=7+remaining ∧
      AdmittedBiosUntil Protected halt remaining (evconSelectedBody (evconReturnDispatch auxiliary before)) actual world after events ∧
      EvconBodyContinuationPost semantic.eval before (evconSelectedBody (evconReturnDispatch auxiliary before)) currentClause bodyTail body ∧
      RuntimeSpareRep semantic (evconSelectedBody (evconReturnDispatch auxiliary before)) limit := by
  obtain ⟨auxiliary,pushCount,dispatchCost,dispatchTail,dispatchCode,frame⟩ :=
    admitted_evcon_return_dispatch_bounded_until code entry upper bounded excluded observed
  let restored := evconReturnDispatch auxiliary before
  have nonzero := evcon_non_nil_word rep.runtime.evaluation.heap.capacity predicateBound predicateWord nonNil
  have restoredIp : restored.ip=402 := by
    have encoded : restored.ip=BitVec.ofNat 16 402 := by
      simpa only [if_neg nonzero] using evcon_return_ip entry auxiliary
    exact encoded.trans (by decide)
  have restoredNat : (restored.regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [frame.stack]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have capacity := (before.regs .sp).isLt
    omega
  obtain ⟨pushAuxiliary,cadrCount,pushCost,pushTail⟩ := admitted_evcon_return_until_cpu_head dispatchCode .selected restoredIp
    (excluded _ (by rw [restoredNat]; exact bounded)) dispatchTail
  have fixedPush : RuntimeCore.execute pushAuxiliary (evconReturnSiteInstruction .selected)
      (evconReturnSiteLength .selected) restored=evconSelectedPush restored := rfl
  rw [fixedPush] at pushTail
  have restoredCs : restored.segments .cs=0x7c0 := (congrFun frame.segments .cs).trans cs
  have restoredSs : restored.segments .ss=0x7c0 := (congrFun frame.segments .ss).trans ss
  have layout : StackWordLayout restored (restored.regs .sp-2) :=
    stack_decrement_layout (st := restored) restoredCs restoredSs 2
      (by rw [restoredNat]; omega) (by rw [restoredNat]; omega)
  have pushCode : RuntimeCodeLoaded (evconSelectedPush restored) :=
    push_runtime_loaded dispatchCode layout (.memory ⟨some .di,none,0,.ds⟩) 2
  have pushIp : (evconSelectedPush restored).ip=404 := by
    change restored.ip+2=404
    rw [restoredIp]
    rfl
  have pushSp : (evconSelectedPush restored).regs .sp=restored.regs .sp-2 := rfl
  have pushNat : ((evconSelectedPush restored).regs .sp).toNat=(before.regs .sp).toNat := by
    rw [pushSp,show (2 : Word)=BitVec.ofNat 16 2 from by decide,
      word_decrement_toNat (restored.regs .sp) 2 (by rw [restoredNat]; omega),restoredNat]
    omega
  obtain ⟨remaining,cadrCost,cadrTail⟩ := admitted_evcon_evcadr_bounded_until pushCode pushIp
    (by rw [pushNat]; exact upper) (by rw [pushNat]; exact bounded) excluded pushTail
  change AdmittedBiosUntil Protected halt remaining (evconSelectedBody restored) actual world after events at cadrTail
  have setup := evcon_selected_runtime_spare_bios rep predicateWord predicateBound nonNil saved
    clausesCell tailCell bodyCell code entry bx cs ss lower upper atomicBelow floor auxiliary
  exact ⟨auxiliary,remaining,by omega,cadrTail,setup.2.1,setup.2.2⟩


end SectorLisp.X86.FirmwareAdmittedEvconSelectedObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvconSelectedObservedCurrentDraft.admitted_evcon_evcadr_bounded_until
#print axioms SectorLisp.X86.FirmwareAdmittedEvconSelectedObservedCurrentDraft.admitted_evcon_selected_bounded_until

namespace SectorLisp.X86.FirmwareAdmittedEvconSelectedObservedCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

theorem admitted_evcon_selected_original_observed_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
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
    (predicateIH : AdmittedRuntimeEvalObservedGoal Compatible Protected input middle limit predicateReserve test environment predicate firstEvents)
    (bodyIH : AdmittedRuntimeEvalObservedGoal Compatible Protected middle output limit bodyReserve body environment result secondEvents) :
    AdmittedRuntimeEvconObservedGoal Compatible Protected input output limit
      (AssemblyConcrete.evconStackReserve predicateReserve bodyReserve) clauses environment result (firstEvents++secondEvents) := by
  intro before parent invariant initial count actual after actualEvents observed
  obtain ⟨predicateCount,returnedCount,returned,tailEvents,cost,eventOrder,first,guarded,last,predicatePost,predicateRep,predicateCompatible⟩ :=
    FirmwareAdmittedEvconPredicateCurrentDraft.admitted_evcon_predicate_original_observed_cut
      transport parent invariant clausesCell clauseCell predicateIH initial observed
  have bounds := AssemblyConcrete.evcon_stack_reserve_bounds predicateReserve bodyReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  have returnedNat : (returned.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [predicatePost.stack]
    exact word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have returnedLower : 512≤(returned.regs .sp).toNat := by rw [returnedNat]; have lower := floor.1; omega
  have returnedUpper : (returned.regs .sp).toNat+3<32768 := by
    rw [returnedNat]
    have lower := floor.1
    have upper := parent.room.upper
    omega
  have returnedBounded : (returned.regs .sp).toNat+2≤(before.regs .sp).toNat := by
    rw [returnedNat]
    have lower := floor.1
    omega
  have returnedFloor : limit<(returned.regs .sp).toNat := by
    rw [returnedNat]
    have below := floor.2.1
    omega
  have returnedAtomic : ∀ symbol car cdr, middle.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(returned.regs .sp).toNat := by
    intro symbol car cdr defined
    rw [AssemblyConcrete.eval_atomic_fields predicateRun] at defined
    have below := floor.2.2 symbol car cdr defined
    rw [returnedNat]
    omega
  obtain ⟨auxiliary,remaining,selectedCost,bodyTrace,bodyPost,bodyRep⟩ := admitted_evcon_selected_bounded_until
    predicateRep predicatePost.result predicatePost.resultBound nonNil predicatePost.savedClauses
    currentClauses currentTail currentBody predicatePost.code predicatePost.entry (predicatePost.bx.trans parent.bx)
    ((congrFun predicatePost.segments .cs).trans parent.cs) ((congrFun predicatePost.segments .ss).trans parent.ss)
    returnedLower returnedUpper returnedAtomic returnedFloor returnedBounded
    (fun current below crossed => by omega) last
  have bodyEntry := evcon_selected_runtime_call_entry parent.toRuntimeCallPre predicateRun bodyRep predicatePost bodyPost
  have originalLower : 514≤(before.regs .sp).toNat := by have lower := floor.1; omega
  have originalFrame := evcon_selected_tail_frame predicatePost bodyPost parent.ss originalLower parent.room.upper
  have childTrace : AdmittedBiosUntil Protected
      (fun current => ((evconSelectedBody (evconReturnDispatch auxiliary returned)).regs .sp).toNat<(current.regs .sp).toNat)
      remaining (evconSelectedBody (evconReturnDispatch auxiliary returned)) actual middle.eval.world after tailEvents := by
    simpa only [originalFrame.stack] using bodyTrace
  have predicateSetup := evcon_predicate_runtime_spare_bios parent.representation clausesCell clauseCell
    parent.clausesWord parent.code parent.entry parent.cs parent.ss floor.1 parent.room.upper floor.2.2 floor.2.1
  have predicateEntry := evcon_predicate_post_runtime_call_entry parent.toRuntimeCallPre predicateSetup.2.2.1 predicateSetup.2.1
  have middleInvariant := runtime_eval_recursive_invariant predicateEntry invariant predicateRun
  have native := FirmwareAdmittedEvconSelectedCurrentDraft.admitted_evcon_selected_native_seven
    (Protected := Protected) predicateRep predicatePost.result predicatePost.resultBound nonNil predicatePost.savedClauses
    currentClauses currentTail currentBody predicatePost.code predicatePost.entry (predicatePost.bx.trans parent.bx)
    ((congrFun predicatePost.segments .cs).trans parent.cs) ((congrFun predicatePost.segments .ss).trans parent.ss)
    returnedLower returnedUpper returnedAtomic returnedFloor returnedBounded auxiliary
  have bodyCompatible := native.1.compatible transport predicateCompatible
  obtain ⟨bodyCallee,outputRep,eventSound,worldSound,actualCpu,actualBios,compatible⟩ :=
    bodyIH (evconSelectedBody (evconReturnDispatch auxiliary returned)) bodyEntry middleInvariant bodyCompatible
      remaining actual after tailEvents childTrace
  have callerPost := evcon_selected_procedure_compose predicatePost bodyPost bodyCallee parent.ss originalLower parent.room.upper
  exact ⟨callerPost,outputRep,eventOrder.trans (congrArg (fun suffix => firstEvents++suffix) eventSound),
    worldSound,bios_until_steps (admitted_until_erases observed),bios_until_raw (admitted_until_erases observed),compatible⟩


end SectorLisp.X86.FirmwareAdmittedEvconSelectedObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvconSelectedObservedCurrentDraft.admitted_evcon_selected_original_observed_goal

namespace SectorLisp.X86.FirmwareAdmittedEvconSelectedResourceCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft

theorem compatible_runtime_evcon_resource_selected_original_goal_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {input middle output : AssemblyConcrete.RuntimeEvalState}
    {clauses clause rest test payload environment predicate currentClause currentRest ignored bodyTail body bodyRest result : Ptr}
    {firstEvents secondEvents : List BiosEvent} {predicateReserve bodyReserve : Nat}
    (clausesCell : AssemblyLisp.fetch input.eval clauses=some (clause,rest))
    (clauseCell : AssemblyLisp.fetch input.eval clause=some (test,payload))
    (predicateBudget : RuntimeEvalResourceBudget policy limit input test environment
      middle predicate firstEvents predicateReserve)
    (nonNil : predicate≠.atom 0)
    (currentClauses : AssemblyLisp.fetch middle.eval clauses=some (currentClause,currentRest))
    (currentTail : AssemblyLisp.fetch middle.eval currentClause=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch middle.eval bodyTail=some (body,bodyRest))
    (bodyBudget : RuntimeEvalResourceBudget policy limit middle body environment
      output result secondEvents bodyReserve)
    (predicateGoals :
      AdmittedRuntimeEvalFirstReturnGoal Compatible Protected input middle limit
        predicateReserve test environment predicate firstEvents ∧
      AdmittedRuntimeEvalObservedGoal Compatible Protected input middle limit
        predicateReserve test environment predicate firstEvents)
    (bodyGoals :
      AdmittedRuntimeEvalFirstReturnGoal Compatible Protected middle output limit
        bodyReserve body environment result secondEvents ∧
      AdmittedRuntimeEvalObservedGoal Compatible Protected middle output limit
        bodyReserve body environment result secondEvents) :
    AdmittedRuntimeEvconFirstReturnGoal Compatible Protected input output limit
      (AssemblyConcrete.evconStackReserve predicateReserve bodyReserve)
      clauses environment result (firstEvents++secondEvents) ∧
    AdmittedRuntimeEvconObservedGoal Compatible Protected input output limit
      (AssemblyConcrete.evconStackReserve predicateReserve bodyReserve)
      clauses environment result (firstEvents++secondEvents) := by
  have predicateRun := runtime_eval_resource_budget_semantics predicateBudget
  exact ⟨FirmwareAdmittedEvconSelectedCurrentDraft.admitted_evcon_selected_original_first_goal transport clausesCell clauseCell
      predicateRun nonNil currentClauses currentTail currentBody predicateGoals.1 bodyGoals.1,
    FirmwareAdmittedEvconSelectedObservedCurrentDraft.admitted_evcon_selected_original_observed_goal transport clausesCell clauseCell
      predicateRun nonNil currentClauses currentTail currentBody predicateGoals.2 bodyGoals.2⟩


end SectorLisp.X86.FirmwareAdmittedEvconSelectedResourceCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvconSelectedResourceCurrentDraft.compatible_runtime_evcon_resource_selected_original_goal_pair
