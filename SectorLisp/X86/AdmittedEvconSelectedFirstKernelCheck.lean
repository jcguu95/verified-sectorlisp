import SectorLisp.X86.EvconUniformRuntimeBios
import SectorLisp.X86.AdmittedFullCorePrefixKernelCheck
import SectorLisp.X86.ContextualCpuFrameKernelCheck
import SectorLisp.X86.AdmittedPrefixAppendKernelCheck
import SectorLisp.X86.RuntimeResourceBudget
import SectorLisp.X86.EvconRuntimeSpareBios
import SectorLisp.X86.AdmittedChildPrefixKernelCheck
import SectorLisp.X86.AdmittedTokenParentPrefixesKernelCheck
import SectorLisp.X86.AdmittedEvconSkippedResourceKernelCheck

namespace SectorLisp.X86.FirmwareAdmittedEvconSelectedCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareCpuWriteFrameDraft

/- SOURCE_ONLY. The exact accepted POP/TEST/JZ proof supplies a generic
three-edge native prefix for either predicate result, preserving actual AF. -/
private theorem current_evcon_dispatch_three
    {Protected : Address → Prop} {before : State} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=397)
    (upper : (before.regs .sp).toNat+3<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling)
    (auxiliary : Bool) (world : BiosWorld) :
    AdmittedBiosPrefix Protected (fun machine => ceiling<(machine.regs .sp).toNat)
      3 before (evconReturnDispatch auxiliary before) world world [] ∧
    EvconReturnFrame before (evconReturnDispatch auxiliary before) := by
  have restoredCode : RuntimeCodeLoaded (evconRestore before) := code
  have testedCode : RuntimeCodeLoaded (evconPredicateTest auxiliary before) := code
  have dispatchedCode : RuntimeCodeLoaded (evconReturnDispatch auxiliary before) := by
    have frame := evcon_return_frame auxiliary before
    intro i bound
    simpa only [frame.memory,frame.segments] using code i bound
  have restoredIp : (evconRestore before).ip=398 := by
    change before.ip+1=398
    rw [entry]
    rfl
  have testedIp : (evconPredicateTest auxiliary before).ip=400 := by
    change before.ip+1+2=400
    rw [entry]
    rfl
  have restoredSp : (evconRestore before).regs .sp=before.regs .sp+2 := rfl
  have testedSp : (evconPredicateTest auxiliary before).regs .sp=before.regs .sp+2 := rfl
  have dispatchedSp : (evconReturnDispatch auxiliary before).regs .sp=before.regs .sp+2 :=
    (evcon_return_frame auxiliary before).stack
  have two : (2 : Word)=BitVec.ofNat 16 2 := by decide
  have addedNat : (before.regs .sp+2).toNat=(before.regs .sp).toNat+2 := by
    rw [two,BitVec.toNat_add]
    change ((before.regs .sp).toNat+2)%65536=(before.regs .sp).toNat+2
    exact Nat.mod_eq_of_lt (by omega)
  have first : RuntimeCore.Step before (evconRestore before) :=
    ⟨false,evcon_return_site_step code .restore entry false⟩
  have second : RuntimeCore.Step (evconRestore before) (evconPredicateTest auxiliary before) :=
    ⟨auxiliary,evcon_return_site_step restoredCode .test restoredIp auxiliary⟩
  have third : RuntimeCore.Step (evconPredicateTest auxiliary before)
      (evconReturnDispatch auxiliary before) :=
    ⟨false,evcon_return_site_step testedCode .branch testedIp false⟩
  have outsideFirst : OutsideInterpreterWriteFrame before (evconRestore before) := by
    intro point outside
    rfl
  have outsideSecond : OutsideInterpreterWriteFrame
      (evconRestore before) (evconPredicateTest auxiliary before) := by
    intro point outside
    rfl
  have outsideThird : OutsideInterpreterWriteFrame
      (evconPredicateTest auxiliary before) (evconReturnDispatch auxiliary before) := by
    intro point outside
    exact congrFun (evcon_return_frame auxiliary before).memory point
  have activeFirst : ¬ceiling<(before.regs .sp).toNat := by omega
  have activeSecond : ¬ceiling<((evconRestore before).regs .sp).toNat := by
    rw [restoredSp,addedNat]
    omega
  have activeThird : ¬ceiling<((evconPredicateTest auxiliary before).regs .sp).toNat := by
    rw [testedSp,addedNat]
    omega
  exact ⟨.cpu activeFirst first outsideFirst
      (.cpu activeSecond second outsideSecond
        (.cpu activeThird third outsideThird (.zero _ _))),
    evcon_return_frame auxiliary before⟩

/- SOURCE_ONLY. Genuine POP397/TEST398/JZ400/PUSH402/POP404/CDR405/CAR407.
All current semantic fetches and the complete spare post stay unchanged.
The single physical write stores the real DS:[DI] word inside the boot RAM. -/
private theorem current_evcadr_three
    {Protected : Address → Prop} {before : State} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=404)
    (upper : (before.regs .sp).toNat+3<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling) (world : BiosWorld) :
    AdmittedBiosPrefix Protected (fun machine => ceiling<(machine.regs .sp).toNat)
      3 before (evCadr3 before) world world [] := by
  have firstCode : RuntimeCodeLoaded (evCadr1 before) := code
  have secondCode : RuntimeCodeLoaded (evCadr2 before) := firstCode
  have firstIp : (evCadr1 before).ip=405 := by
    change before.ip+1=405
    rw [entry]
    rfl
  have secondIp : (evCadr2 before).ip=407 := by
    change before.ip+1+2=407
    rw [entry]
    rfl
  have firstSp : (evCadr1 before).regs .sp=before.regs .sp+2 := rfl
  have firstNat : ((evCadr1 before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [firstSp]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    omega
  have secondSp : (evCadr2 before).regs .sp=(evCadr1 before).regs .sp := rfl
  have firstStep : RuntimeCore.Step before (evCadr1 before) :=
    RuntimeCore.base_step_lift ⟨false,LogicCore.base_step_all_choices
      (evcadr_site_step code .restore entry) false⟩
  have secondStep : RuntimeCore.Step (evCadr1 before) (evCadr2 before) :=
    RuntimeCore.base_step_lift ⟨false,LogicCore.base_step_all_choices
      (evcadr_site_step firstCode .tail firstIp) false⟩
  have thirdStep : RuntimeCore.Step (evCadr2 before) (evCadr3 before) :=
    RuntimeCore.base_step_lift ⟨false,LogicCore.base_step_all_choices
      (evcadr_site_step secondCode .body secondIp) false⟩
  have firstOutside : OutsideInterpreterWriteFrame before (evCadr1 before) := by
    intro point outside
    rfl
  have secondOutside : OutsideInterpreterWriteFrame (evCadr1 before) (evCadr2 before) := by
    intro point outside
    rfl
  have thirdOutside : OutsideInterpreterWriteFrame (evCadr2 before) (evCadr3 before) := by
    intro point outside
    rfl
  have activeFirst : ¬ceiling<(before.regs .sp).toNat := by omega
  have activeSecond : ¬ceiling<((evCadr1 before).regs .sp).toNat := by rw [firstNat]; omega
  have activeThird : ¬ceiling<((evCadr2 before).regs .sp).toNat := by rw [secondSp,firstNat]; omega
  exact .cpu activeFirst firstStep firstOutside
    (.cpu activeSecond secondStep secondOutside
      (.cpu activeThird thirdStep thirdOutside (.zero _ _)))

private theorem current_evcon_selected_four
    {Protected : Address → Prop} {before : State} {ceiling : Nat}
    (code : RuntimeCodeLoaded before) (entry : before.ip=402)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat≤ceiling) (world : BiosWorld) :
    AdmittedBiosPrefix Protected (fun machine => ceiling<(machine.regs .sp).toNat)
      4 before (evconSelectedBody before) world world [] := by
  have layout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have pushCode : RuntimeCodeLoaded (evconSelectedPush before) :=
    push_runtime_loaded code layout (.memory ⟨some .di,none,0,.ds⟩) 2
  have pushIp : (evconSelectedPush before).ip=404 := by
    change before.ip+2=404
    rw [entry]
    rfl
  have pushSp : (evconSelectedPush before).regs .sp=before.regs .sp-2 := rfl
  have pushNat : ((evconSelectedPush before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [pushSp,show (2 : Word)=BitVec.ofNat 16 2 from by decide]
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  have pushStep : RuntimeCore.Step before (evconSelectedPush before) :=
    ⟨false,evcon_return_site_step code .selected entry false⟩
  have pushOutside : OutsideInterpreterWriteFrame before (evconSelectedPush before) := by
    have noWrap : (before.regs .sp-2).toNat+1<65536 := by
      rw [show (2 : Word)=BitVec.ofNat 16 2 from by decide,
        word_decrement_toNat (before.regs .sp) 2 (by omega)]
      omega
    have actualFrame := store_word_outside before
      .ss ss (before.regs .sp-2) (loadWord before .ds (before.regs .di)) noWrap
    intro point outside
    rw [evcon_selected_push_memory]
    exact actualFrame point outside
  have activePush : ¬ceiling<(before.regs .sp).toNat := by omega
  have tailUpper : ((evconSelectedPush before).regs .sp).toNat+3<32768 := by
    rw [pushNat]
    omega
  have tailBounded : ((evconSelectedPush before).regs .sp).toNat+2≤ceiling := by
    rw [pushNat]
    omega
  have tail := current_evcadr_three (Protected:=Protected) pushCode pushIp tailUpper tailBounded world
  exact .cpu activePush pushStep pushOutside tail

theorem admitted_evcon_selected_native_seven
    {Protected : Address → Prop} {before : State} {ceiling : Nat}
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit : Nat}
    {predicate clauses currentClause currentRest ignored bodyTail body rest : Ptr}
    (rep : RuntimeSpareRep semantic before limit)
    (predicateWord : before.regs .ax=encodePtr predicate)
    (predicateBound : PtrInHeap semantic.eval.data.next predicate) (nonNil : predicate≠.atom 0)
    (saved : loadWord before .ss (before.regs .sp)=encodePtr clauses)
    (clausesCell : AssemblyLisp.fetch semantic.eval clauses=some (currentClause,currentRest))
    (tailCell : AssemblyLisp.fetch semantic.eval currentClause=some (ignored,bodyTail))
    (bodyCell : AssemblyLisp.fetch semantic.eval bodyTail=some (body,rest))
    (code : RuntimeCodeLoaded before) (entry : before.ip=397) (bx : before.regs .bx=2)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 512≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768)
    (atomicBelow : ∀ symbol car cdr, semantic.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(before.regs .sp).toNat)
    (floor : limit<(before.regs .sp).toNat) (bounded : (before.regs .sp).toNat+2≤ceiling)
    (auxiliary : Bool) :
    AdmittedBiosPrefix Protected (fun machine => ceiling<(machine.regs .sp).toNat)
      7 before (evconSelectedBody (evconReturnDispatch auxiliary before))
      semantic.eval.world semantic.eval.world [] ∧
    EvconBodyContinuationPost semantic.eval before
      (evconSelectedBody (evconReturnDispatch auxiliary before)) currentClause bodyTail body ∧
    RuntimeSpareRep semantic (evconSelectedBody (evconReturnDispatch auxiliary before)) limit := by
  obtain ⟨dispatchPrefix,frame⟩ := current_evcon_dispatch_three
    (Protected := Protected) code entry upper bounded auxiliary semantic.eval.world
  let restored := evconReturnDispatch auxiliary before
  have restoredCode : RuntimeCodeLoaded restored := by
    change RuntimeCodeLoaded (evconReturnDispatch auxiliary before)
    intro i bound
    simpa only [frame.memory,frame.segments] using code i bound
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
  have restoredCs : restored.segments .cs=0x7c0 := (congrFun frame.segments .cs).trans cs
  have restoredSs : restored.segments .ss=0x7c0 := (congrFun frame.segments .ss).trans ss
  have nativeFour := current_evcon_selected_four (Protected := Protected) restoredCode restoredIp
    restoredCs restoredSs (by rw [restoredNat]; omega) (by rw [restoredNat]; omega)
    (by rw [restoredNat]; exact bounded) semantic.eval.world
  have whole : AdmittedBiosPrefix Protected (fun machine => ceiling<(machine.regs .sp).toNat)
      7 before (evconSelectedBody restored) semantic.eval.world semantic.eval.world [] := by
    simpa only [List.nil_append] using dispatchPrefix.append_prefix nativeFour
  have calibration := evcon_selected_runtime_spare_bios rep predicateWord predicateBound nonNil saved
    clausesCell tailCell bodyCell code entry bx cs ss lower upper atomicBelow floor auxiliary
  exact ⟨whole,calibration.2.1,calibration.2.2⟩

end SectorLisp.X86.FirmwareAdmittedEvconSelectedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvconSelectedCurrentDraft.admitted_evcon_selected_native_seven

namespace SectorLisp.X86.FirmwareAdmittedEvconSelectedCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedEvconPredicateCurrentDraft

theorem admitted_evcon_selected_original_first_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle output : AssemblyConcrete.RuntimeEvalState}
    {limit predicateReserve bodyReserve : Nat}
    {clauses clause rest test payload environment predicate currentClause currentRest ignored bodyTail body bodyRest result : Ptr}
    {firstEvents secondEvents : List BiosEvent}
    (clausesCell : AssemblyLisp.fetch input.eval clauses=some (clause,rest))
    (clauseCell : AssemblyLisp.fetch input.eval clause=some (test,payload))
    (predicateRun : AssemblyConcrete.Eval readerContext printContext
      input test environment middle predicate firstEvents)
    (nonNil : predicate≠.atom 0)
    (currentClauses : AssemblyLisp.fetch middle.eval clauses=some (currentClause,currentRest))
    (currentTail : AssemblyLisp.fetch middle.eval currentClause=some (ignored,bodyTail))
    (currentBody : AssemblyLisp.fetch middle.eval bodyTail=some (body,bodyRest))
    (predicateIH : AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
      input middle limit predicateReserve test environment predicate firstEvents)
    (bodyIH : AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
      middle output limit bodyReserve body environment result secondEvents) :
    AdmittedRuntimeEvconFirstReturnGoal Compatible Protected input output limit
      (AssemblyConcrete.evconStackReserve predicateReserve bodyReserve)
      clauses environment result (firstEvents++secondEvents) := by
  intro before parent invariant initial
  obtain ⟨predicateCount,returned,predicateFirst,predicatePrefix,predicatePost,
      predicateRep,predicateCompatible⟩ :=
    admitted_evcon_predicate_original_first_prefix transport parent invariant
      clausesCell clauseCell predicateIH initial
  have bounds := AssemblyConcrete.evcon_stack_reserve_bounds predicateReserve bodyReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  have returnedNat : (returned.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [predicatePost.stack]
    exact word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have returnedUpper : (returned.regs .sp).toNat+3<32768 := by
    rw [returnedNat]
    have lower := floor.1
    have upper := parent.room.upper
    omega
  have returnedBounded : (returned.regs .sp).toNat+2≤(before.regs .sp).toNat := by
    rw [returnedNat]
    have lower := floor.1
    omega
  have returnedLower : 512≤(returned.regs .sp).toNat := by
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
  obtain ⟨selectedPrefix,bodyPost,bodyRep⟩ :=
    admitted_evcon_selected_native_seven (Protected := Protected) predicateRep
      predicatePost.result predicatePost.resultBound nonNil predicatePost.savedClauses
      currentClauses currentTail currentBody predicatePost.code predicatePost.entry
      (predicatePost.bx.trans parent.bx) ((congrFun predicatePost.segments .cs).trans parent.cs)
      ((congrFun predicatePost.segments .ss).trans parent.ss) returnedLower returnedUpper
      returnedAtomic returnedFloor returnedBounded false
  have bodyEntry := evcon_selected_runtime_call_entry parent.toRuntimeCallPre
    predicateRun bodyRep predicatePost bodyPost
  obtain ⟨full,entryPrefix,setup,predicateEntry,childCompatible⟩ :=
    admitted_evcon_predicate_original_entry transport parent clausesCell clauseCell initial
  have middleInvariant := runtime_eval_recursive_invariant predicateEntry invariant predicateRun
  obtain ⟨bodyCount,out,next,actualEvents,bodyFirst,bodyCallee,outputRep,
      eventSound,worldSound,tailCpu,tailBios,bodyCompatible⟩ :=
    bodyIH (evconSelectedBody (evconReturnDispatch false returned)) bodyEntry middleInvariant
      (selectedPrefix.compatible transport predicateCompatible)
  rw [eventSound,worldSound] at bodyFirst
  rw [worldSound] at bodyCompatible
  have originalLower : 514≤(before.regs .sp).toNat := by
    have lower := floor.1
    omega
  have originalFrame := evcon_selected_tail_frame predicatePost bodyPost parent.ss originalLower parent.room.upper
  have sameChild : AdmittedBiosUntil Protected
      (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      bodyCount (evconSelectedBody (evconReturnDispatch false returned)) out
      middle.eval.world output.eval.world secondEvents := by
    simpa only [originalFrame.stack] using bodyFirst
  have whole : AdmittedBiosUntil Protected
      (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      ((4+predicateCount)+(7+bodyCount)) before out
      input.eval.world output.eval.world (firstEvents++secondEvents) := by
    simpa only [List.nil_append] using predicatePrefix.append_until
      (selectedPrefix.append_until sameChild)
  have callerPost := evcon_selected_procedure_compose predicatePost bodyPost
    bodyCallee parent.ss originalLower parent.room.upper
  exact ⟨(4+predicateCount)+(7+bodyCount),out,output.eval.world,firstEvents++secondEvents,
    whole,callerPost,outputRep,rfl,rfl,bios_until_steps (admitted_until_erases whole),
    bios_until_raw (admitted_until_erases whole),bodyCompatible⟩


end SectorLisp.X86.FirmwareAdmittedEvconSelectedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvconSelectedCurrentDraft.admitted_evcon_selected_original_first_goal
