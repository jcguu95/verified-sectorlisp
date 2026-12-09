import SectorLisp.X86.AdmittedEvconNativeEntryKernelCheck
import SectorLisp.X86.AdmittedEvconPredicateCutKernelCheck
import SectorLisp.X86.EvconUniformRuntimeBios
import SectorLisp.X86.AdmittedFullCorePrefixKernelCheck
import SectorLisp.X86.ContextualCpuFrameKernelCheck
import SectorLisp.X86.AdmittedPrefixAppendKernelCheck
import SectorLisp.X86.RuntimeResourceBudget
import SectorLisp.X86.EvconRuntimeSpareBios
import SectorLisp.X86.AdmittedChildPrefixKernelCheck
import SectorLisp.X86.AdmittedTokenParentPrefixesKernelCheck








namespace SectorLisp.X86.FirmwareAdmittedEvconSkippedCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY, not kernel checked. Actual POP397/TEST398/JZ400/MOV388.
The ceiling is the caller's original SP; the caller derives bounded from its
original predicate-return stack equation. No successful run is a premise. -/
theorem admitted_evcon_skipped_native_four
    {Protected : Address → Prop} {before : State} {ceiling : Nat}
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit : Nat}
    {clauses ignored tail : Ptr}
    (rep : RuntimeSpareRep semantic before limit)
    (current : AssemblyLisp.fetch semantic.eval clauses=some (ignored,tail))
    (saved : loadWord before .ss (before.regs .sp)=encodePtr clauses)
    (nil : before.regs .ax=0) (code : RuntimeCodeLoaded before)
    (entry : before.ip=397) (bx : before.regs .bx=2)
    (upper : (before.regs .sp).toNat+3<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling)
    (auxiliary : Bool) :
    AdmittedBiosPrefix Protected
      (fun machine => ceiling<(machine.regs .sp).toNat)
      4 before (evconSkipped auxiliary before) semantic.eval.world semantic.eval.world [] ∧
    RuntimeCore.Steps 4 before (evconSkipped auxiliary before) ∧
    EvconSkipPost semantic.eval before (evconSkipped auxiliary before) tail ∧
    RuntimeSpareRep semantic (evconSkipped auxiliary before) limit := by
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
  have dispatchedIp : (evconReturnDispatch auxiliary before).ip=388 := by
    have encoded : (evconReturnDispatch auxiliary before).ip=BitVec.ofNat 16 388 := by
      simpa only [if_pos nil] using evcon_return_ip entry auxiliary
    exact encoded.trans (by decide)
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
  have fourth : RuntimeCore.Step (evconReturnDispatch auxiliary before)
      (evconSkipped auxiliary before) :=
    ⟨false,evcon_return_site_step dispatchedCode .skip dispatchedIp false⟩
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
  have outsideFourth : OutsideInterpreterWriteFrame
      (evconReturnDispatch auxiliary before) (evconSkipped auxiliary before) := by
    intro point outside
    rfl
  have activeFirst : ¬ceiling<(before.regs .sp).toNat := by omega
  have activeSecond : ¬ceiling<((evconRestore before).regs .sp).toNat := by
    rw [restoredSp,addedNat]
    omega
  have activeThird : ¬ceiling<((evconPredicateTest auxiliary before).regs .sp).toNat := by
    rw [testedSp,addedNat]
    omega
  have activeFourth : ¬ceiling<((evconReturnDispatch auxiliary before).regs .sp).toNat := by
    rw [dispatchedSp,addedNat]
    omega
  have actualPrefix : AdmittedBiosPrefix Protected
      (fun machine => ceiling<(machine.regs .sp).toNat)
      4 before (evconSkipped auxiliary before) semantic.eval.world semantic.eval.world [] :=
    .cpu activeFirst first outsideFirst
      (.cpu activeSecond second outsideSecond
        (.cpu activeThird third outsideThird
          (.cpu activeFourth fourth outsideFourth (.zero _ _))))
  have calibration := evcon_skipped_runtime_spare_bios rep current saved nil code entry bx auxiliary
  exact ⟨actualPrefix,.succ first (.succ second (.succ third (.succ fourth (.zero _)))),
    calibration.2.1,calibration.2.2⟩

end SectorLisp.X86.FirmwareAdmittedEvconSkippedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvconSkippedCurrentDraft.admitted_evcon_skipped_native_four


namespace SectorLisp.X86.FirmwareAdmittedEvconPredicateCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY, not kernel checked. Reuse the original predicate First IH,
retaining its actual admitted services and full post. The child's halt guard
is weakened only into the original Evcon parent prefix; no Raw trace is lifted. -/
theorem admitted_evcon_predicate_original_first_prefix
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input middle : AssemblyConcrete.RuntimeEvalState} {before : State}
    {limit predicateReserve continuationReserve : Nat}
    {clauses clause rest test payload environment predicate : Ptr}
    {firstEvents : List BiosEvent}
    (parent : RuntimeEvconEntry input before limit
      (AssemblyConcrete.evconStackReserve predicateReserve continuationReserve) clauses environment)
    (invariant : RuntimeRecursiveInvariant input)
    (clausesCell : AssemblyLisp.fetch input.eval clauses=some (clause,rest))
    (clauseCell : AssemblyLisp.fetch input.eval clause=some (test,payload))
    (predicateIH : AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
      input middle limit predicateReserve test environment predicate firstEvents)
    (initial : Compatible before input.eval.world) :
    ∃ predicateCount returned,
      AdmittedBiosUntil Protected
        (fun machine => ((evconPrep4 before).regs .sp).toNat<(machine.regs .sp).toNat)
        predicateCount (evconPrep4 before) returned input.eval.world middle.eval.world firstEvents ∧
      AdmittedBiosPrefix Protected
        (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
        (4+predicateCount) before returned input.eval.world middle.eval.world firstEvents ∧
      EvconPredicateReturnPost input.eval middle.eval before returned clauses predicate ∧
      RuntimeSpareRep middle returned limit ∧ Compatible returned middle.eval.world := by
  obtain ⟨full,actualPrefix,setup,childEntry,childCompatible⟩ :=
    admitted_evcon_predicate_original_entry transport parent clausesCell clauseCell initial
  obtain ⟨predicateCount,returned,next,actualEvents,first,callee,represented,
      eventSound,worldSound,cpu,bios,compatible⟩ :=
    predicateIH (evconPrep4 before) childEntry invariant childCompatible
  rw [eventSound,worldSound] at first
  rw [worldSound] at compatible
  have bounds := AssemblyConcrete.evcon_stack_reserve_bounds predicateReserve continuationReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  have firstNat : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have secondNat : (before.regs .sp-2-2).toNat=(before.regs .sp-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2) 2 (by rw [firstNat]; have lower := floor.1; omega)
  have calledNat : ((evconPrep4 before).regs .sp).toNat=(before.regs .sp).toNat-4 := by
    rw [setup.stack,secondNat,firstNat]
    omega
  have included : ∀ machine : State,
      (before.regs .sp).toNat<(machine.regs .sp).toNat →
      ((evconPrep4 before).regs .sp).toNat<(machine.regs .sp).toNat := by
    intro machine crossed
    rw [calledNat]
    omega
  have guarded := admitted_child_until_parent_prefix included first
  have whole : AdmittedBiosPrefix Protected
      (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      (4+predicateCount) before returned input.eval.world middle.eval.world firstEvents := by
    simpa only [List.nil_append] using actualPrefix.append_prefix guarded
  have returnedPost := evcon_predicate_return_bridge setup callee parent.entry parent.ss
    floor.1 parent.room.upper
  exact ⟨predicateCount,returned,first,whole,returnedPost,represented,compatible⟩

end SectorLisp.X86.FirmwareAdmittedEvconPredicateCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvconPredicateCurrentDraft.admitted_evcon_predicate_original_first_prefix

namespace SectorLisp.X86.FirmwareAdmittedEvconSkippedCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedEvconPredicateCurrentDraft

/- SOURCE_ONLY; host includes r1779 native4 and r1780 predicate First prefix.
The original semantic predicate run derives the recursive invariant and tail
entry. Both child obligations remain the original uniform admitted First IHs. -/
theorem admitted_evcon_skipped_original_first_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle output : AssemblyConcrete.RuntimeEvalState}
    {limit predicateReserve tailReserve : Nat}
    {clauses clause rest test payload environment ignored tail result : Ptr}
    {firstEvents secondEvents : List BiosEvent}
    (clausesCell : AssemblyLisp.fetch input.eval clauses=some (clause,rest))
    (clauseCell : AssemblyLisp.fetch input.eval clause=some (test,payload))
    (predicateRun : AssemblyConcrete.Eval readerContext printContext
      input test environment middle (.atom 0) firstEvents)
    (currentTail : AssemblyLisp.fetch middle.eval clauses=some (ignored,tail))
    (predicateIH : AdmittedRuntimeEvalFirstReturnGoal Compatible Protected
      input middle limit predicateReserve test environment (.atom 0) firstEvents)
    (tailIH : AdmittedRuntimeEvconFirstReturnGoal Compatible Protected
      middle output limit tailReserve tail environment result secondEvents) :
    AdmittedRuntimeEvconFirstReturnGoal Compatible Protected input output limit
      (AssemblyConcrete.evconStackReserve predicateReserve tailReserve)
      clauses environment result (firstEvents++secondEvents) := by
  intro before parent invariant initial
  obtain ⟨predicateCount,returned,predicateFirst,predicatePrefix,predicatePost,
      predicateRep,predicateCompatible⟩ :=
    admitted_evcon_predicate_original_first_prefix transport parent invariant
      clausesCell clauseCell predicateIH initial
  have bounds := AssemblyConcrete.evcon_stack_reserve_bounds predicateReserve tailReserve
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
  have nil : returned.regs .ax=0 := predicatePost.result.trans (by decide)
  obtain ⟨skipPrefix,skipRuntime,skipPost,tailRep⟩ :=
    admitted_evcon_skipped_native_four (Protected := Protected) predicateRep currentTail predicatePost.savedClauses
      nil predicatePost.code predicatePost.entry (predicatePost.bx.trans parent.bx)
      returnedUpper returnedBounded false
  have tailEntry := evcon_skipped_runtime_call_entry parent.toRuntimeCallPre
    predicateRun tailRep predicatePost skipPost
  obtain ⟨full,entryPrefix,setup,predicateEntry,childCompatible⟩ :=
    admitted_evcon_predicate_original_entry transport parent clausesCell clauseCell initial
  have middleInvariant := runtime_eval_recursive_invariant predicateEntry invariant predicateRun
  obtain ⟨tailCount,out,next,actualEvents,tailFirst,tailPost,outputRep,
      eventSound,worldSound,tailCpu,tailBios,tailCompatible⟩ :=
    tailIH (evconSkipped false returned) tailEntry middleInvariant
      (skipPrefix.compatible transport predicateCompatible)
  rw [eventSound,worldSound] at tailFirst
  rw [worldSound] at tailCompatible
  have originalFrame := evcon_skipped_tail_frame predicatePost skipPost
  have sameChild : AdmittedBiosUntil Protected
      (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      tailCount (evconSkipped false returned) out
      middle.eval.world output.eval.world secondEvents := by
    simpa only [originalFrame.stack] using tailFirst
  have whole : AdmittedBiosUntil Protected
      (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      ((4+predicateCount)+(4+tailCount)) before out
      input.eval.world output.eval.world (firstEvents++secondEvents) := by
    simpa only [List.nil_append] using predicatePrefix.append_until
      (skipPrefix.append_until sameChild)
  have callerPost := evcon_skipped_procedure_compose predicatePost skipPost
    tailPost parent.room.upper
  exact ⟨(4+predicateCount)+(4+tailCount),out,output.eval.world,firstEvents++secondEvents,
    whole,callerPost,outputRep,rfl,rfl,bios_until_steps (admitted_until_erases whole),
    bios_until_raw (admitted_until_erases whole),tailCompatible⟩

end SectorLisp.X86.FirmwareAdmittedEvconSkippedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvconSkippedCurrentDraft.admitted_evcon_skipped_original_first_goal


namespace SectorLisp.X86.FirmwareAdmittedEvconSkippedObservedCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft

/- SOURCE_ONLY, not kernel checked. Original bounded continuation proof
retains its full contracts; all three CPU heads now consume the SAME admitted
trace using the independently qualified generic choices-head theorem. No
raw-to-admitted inverse, firmware oracle, or new option limit is used. -/
private theorem observed_evcon_base_action (site : EvconReturnSite) (notTest : site≠.test)
    (before : State) (auxiliary : Bool) :
    RuntimeCore.execute auxiliary (evconReturnSiteInstruction site) (evconReturnSiteLength site) before=
      RuntimeCore.execute false (evconReturnSiteInstruction site) (evconReturnSiteLength site) before := by
  cases site <;> first | rfl | exact False.elim (notTest rfl)

/-- Consume one actual pinned return instruction, retaining the actual TEST
AF and the same guarded tail. CPU decode excludes a firmware substitution. -/
theorem admitted_evcon_return_until_cpu_head {halt : State → Prop} {count : Nat} {before actual : State}
    {Protected : Address → Prop} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : EvconReturnSite)
    (entry : before.ip=BitVec.ofNat 16 (evconReturnSiteOffset site)) (active : ¬halt before)
    (observed : AdmittedBiosUntil Protected halt count before actual world after events) :
    ∃ auxiliary remaining, count=remaining+1 ∧
      AdmittedBiosUntil Protected halt remaining
        (RuntimeCore.execute auxiliary (evconReturnSiteInstruction site) (evconReturnSiteLength site) before)
        actual world after events := by
  obtain ⟨auxiliary,remaining,cost,frame,tail⟩ :=
    FirmwareAdmittedCpuChoicesHeadDraft.admitted_until_cpu_choices_head
      (fun choice => evcon_return_site_step code site entry choice) active observed
  exact ⟨auxiliary,remaining,cost,tail⟩

/-- POP397/TEST398/JZ400 is recovered from the original first-stop trace.
All intermediate SPs equal the nonwrapping returned SP plus two. The actual
TEST AF is retained; neither NIL nor selected is assumed by this dispatch. -/
theorem admitted_evcon_return_dispatch_bounded_until {Protected : Address → Prop} {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=397)
    (upper : (before.regs .sp).toNat+3<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : AdmittedBiosUntil Protected halt count before actual world after events) :
    ∃ auxiliary remaining, count=3+remaining ∧
      AdmittedBiosUntil Protected halt remaining (evconReturnDispatch auxiliary before) actual world after events ∧
      RuntimeCodeLoaded (evconReturnDispatch auxiliary before) ∧ EvconReturnFrame before (evconReturnDispatch auxiliary before) := by
  obtain ⟨restoreAuxiliary,count1,cost1,tail1⟩ := admitted_evcon_return_until_cpu_head code .restore entry
    (excluded _ (by omega)) observed
  rw [observed_evcon_base_action .restore (by decide) _ restoreAuxiliary] at tail1
  change AdmittedBiosUntil Protected halt count1 (evconRestore before) actual world after events at tail1
  have restoreCode : RuntimeCodeLoaded (evconRestore before) := code
  have restoreSp : (evconRestore before).regs .sp=before.regs .sp+2 := rfl
  have restoreNat : ((evconRestore before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [restoreSp]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have capacity := (before.regs .sp).isLt
    omega
  have restoreIp : (evconRestore before).ip=398 := by
    simp [evconRestore,evconReturnSiteInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,setIp,setReg,entry] <;> decide
  obtain ⟨auxiliary,count2,cost2,tail2⟩ := admitted_evcon_return_until_cpu_head restoreCode .test restoreIp
    (excluded _ (by rw [restoreNat]; exact bounded)) tail1
  change AdmittedBiosUntil Protected halt count2 (evconPredicateTest auxiliary before) actual world after events at tail2
  have testCode : RuntimeCodeLoaded (evconPredicateTest auxiliary before) := restoreCode
  have testSp : (evconPredicateTest auxiliary before).regs .sp=(evconRestore before).regs .sp := rfl
  have testIp : (evconPredicateTest auxiliary before).ip=400 := by
    simp [evconRestore,evconPredicateTest,evconReturnSiteInstruction,RuntimeCore.execute,LogicCore.execute,
      FullCore.execute,SectorLisp.X86.execute,setIp,setReg,entry] <;> decide
  obtain ⟨branchAuxiliary,remaining,cost3,tail3⟩ := admitted_evcon_return_until_cpu_head testCode .branch testIp
    (excluded _ (by rw [testSp,restoreNat]; exact bounded)) tail2
  rw [observed_evcon_base_action .branch (by decide) _ branchAuxiliary] at tail3
  change AdmittedBiosUntil Protected halt remaining (evconReturnDispatch auxiliary before) actual world after events at tail3
  have frame := evcon_return_frame auxiliary before
  have outCode : RuntimeCodeLoaded (evconReturnDispatch auxiliary before) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using code index inside
  exact ⟨auxiliary,remaining,by omega,tail3,outCode,frame⟩

/-- The actual NIL return path refetches the current tail at MOV388 and
supplies its full representation. The four instruction inputs remain below
the same caller ceiling; no recursive remainder completion is assumed. -/
theorem admitted_evcon_skipped_bounded_until {Protected : Address → Prop} {halt : State → Prop} {ceiling count : Nat}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit : Nat}
    {clauses ignored tail : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (rep : RuntimeSpareRep semantic before limit)
    (current : AssemblyLisp.fetch semantic.eval clauses=some (ignored,tail))
    (saved : loadWord before .ss (before.regs .sp)=encodePtr clauses) (nil : before.regs .ax=0)
    (code : RuntimeCodeLoaded before) (entry : before.ip=397) (bx : before.regs .bx=2)
    (upper : (before.regs .sp).toNat+3<32768) (bounded : (before.regs .sp).toNat+2≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : AdmittedBiosUntil Protected halt count before actual world after events) :
    ∃ auxiliary remaining, count=4+remaining ∧
      AdmittedBiosUntil Protected halt remaining (evconSkipped auxiliary before) actual world after events ∧
      EvconSkipPost semantic.eval before (evconSkipped auxiliary before) tail ∧
      RuntimeSpareRep semantic (evconSkipped auxiliary before) limit := by
  obtain ⟨auxiliary,skipCount,dispatchCost,dispatchTail,dispatchCode,frame⟩ :=
    admitted_evcon_return_dispatch_bounded_until code entry upper bounded excluded observed
  have skipEntry : (evconReturnDispatch auxiliary before).ip=388 := by
    have encoded : (evconReturnDispatch auxiliary before).ip=BitVec.ofNat 16 388 := by
      simpa only [if_pos nil] using evcon_return_ip entry auxiliary
    exact encoded.trans (by decide)
  have skipNat : ((evconReturnDispatch auxiliary before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [frame.stack]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have capacity := (before.regs .sp).isLt
    omega
  obtain ⟨skipAuxiliary,remaining,skipCost,tailTrace⟩ := admitted_evcon_return_until_cpu_head dispatchCode .skip skipEntry
    (excluded _ (by rw [skipNat]; exact bounded)) dispatchTail
  rw [observed_evcon_base_action .skip (by decide) _ skipAuxiliary] at tailTrace
  change AdmittedBiosUntil Protected halt remaining (evconSkipped auxiliary before) actual world after events at tailTrace
  have setup := evcon_skipped_runtime_spare_bios rep current saved nil code entry bx auxiliary
  exact ⟨auxiliary,remaining,by omega,tailTrace,setup.2.1,setup.2.2⟩

end SectorLisp.X86.FirmwareAdmittedEvconSkippedObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvconSkippedObservedCurrentDraft.admitted_evcon_return_until_cpu_head
#print axioms SectorLisp.X86.FirmwareAdmittedEvconSkippedObservedCurrentDraft.admitted_evcon_return_dispatch_bounded_until
#print axioms SectorLisp.X86.FirmwareAdmittedEvconSkippedObservedCurrentDraft.admitted_evcon_skipped_bounded_until

namespace SectorLisp.X86.FirmwareAdmittedEvconSkippedObservedCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY, not kernel checked. Full original admitted skipped Observed
goal consumes the original trace. Predicate and tail are precisely the two
legal original admitted child Observed IHs. No Raw child IH is required. -/
theorem admitted_evcon_skipped_original_observed_goal
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle output : AssemblyConcrete.RuntimeEvalState} {limit predicateReserve tailReserve : Nat}
    {clauses clause rest test payload environment ignored tail result : Ptr}
    {firstEvents secondEvents : List BiosEvent}
    (clausesCell : AssemblyLisp.fetch input.eval clauses=some (clause,rest))
    (clauseCell : AssemblyLisp.fetch input.eval clause=some (test,payload))
    (predicateRun : AssemblyConcrete.Eval readerContext printContext input test environment middle (.atom 0) firstEvents)
    (currentTail : AssemblyLisp.fetch middle.eval clauses=some (ignored,tail))
    (predicateIH : AdmittedRuntimeEvalObservedGoal Compatible Protected input middle limit predicateReserve test environment (.atom 0) firstEvents)
    (tailIH : AdmittedRuntimeEvconObservedGoal Compatible Protected middle output limit tailReserve tail environment result secondEvents) :
    AdmittedRuntimeEvconObservedGoal Compatible Protected input output limit
      (AssemblyConcrete.evconStackReserve predicateReserve tailReserve) clauses environment result (firstEvents++secondEvents) := by
  intro before parent invariant initial count actual after actualEvents observed
  obtain ⟨predicateCount,returnedCount,returned,tailEvents,cost,eventOrder,first,guarded,last,predicatePost,predicateRep,predicateCompatible⟩ :=
    FirmwareAdmittedEvconPredicateCurrentDraft.admitted_evcon_predicate_original_observed_cut
      transport parent invariant clausesCell clauseCell predicateIH initial observed
  have bounds := AssemblyConcrete.evcon_stack_reserve_bounds predicateReserve tailReserve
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
  have nil : returned.regs .ax=0 := predicatePost.result.trans (by decide)
  obtain ⟨auxiliary,remaining,skipCost,tailTrace,skipPost,tailRep⟩ := admitted_evcon_skipped_bounded_until
    predicateRep currentTail predicatePost.savedClauses nil predicatePost.code predicatePost.entry
    (predicatePost.bx.trans parent.bx) returnedUpper returnedBounded
    (fun current below crossed => by omega) last
  have tailEntry := evcon_skipped_runtime_call_entry parent.toRuntimeCallPre predicateRun tailRep predicatePost skipPost
  have originalFrame := evcon_skipped_tail_frame predicatePost skipPost
  have childTrace : AdmittedBiosUntil Protected
      (fun current => ((evconSkipped auxiliary returned).regs .sp).toNat<(current.regs .sp).toNat)
      remaining (evconSkipped auxiliary returned) actual middle.eval.world after tailEvents := by
    simpa only [originalFrame.stack] using tailTrace
  have predicateSetup := evcon_predicate_runtime_spare_bios parent.representation clausesCell clauseCell
    parent.clausesWord parent.code parent.entry parent.cs parent.ss floor.1 parent.room.upper floor.2.2 floor.2.1
  have predicateEntry := evcon_predicate_post_runtime_call_entry parent.toRuntimeCallPre predicateSetup.2.2.1 predicateSetup.2.1
  have middleInvariant := runtime_eval_recursive_invariant predicateEntry invariant predicateRun
  have native := FirmwareAdmittedEvconSkippedCurrentDraft.admitted_evcon_skipped_native_four
    (Protected := Protected) predicateRep currentTail predicatePost.savedClauses nil predicatePost.code predicatePost.entry
    (predicatePost.bx.trans parent.bx) returnedUpper returnedBounded auxiliary
  have tailCompatible := native.1.compatible transport predicateCompatible
  obtain ⟨tailPost,outputRep,eventSound,worldSound,actualCpu,actualBios,compatible⟩ :=
    tailIH (evconSkipped auxiliary returned) tailEntry middleInvariant tailCompatible
      remaining actual after tailEvents childTrace
  have callerPost := evcon_skipped_procedure_compose predicatePost skipPost tailPost parent.room.upper
  exact ⟨callerPost,outputRep,eventOrder.trans (congrArg (fun suffix => firstEvents++suffix) eventSound),
    worldSound,bios_until_steps (admitted_until_erases observed),
    bios_until_raw (admitted_until_erases observed),compatible⟩

end SectorLisp.X86.FirmwareAdmittedEvconSkippedObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvconSkippedObservedCurrentDraft.admitted_evcon_skipped_original_observed_goal

namespace SectorLisp.X86.FirmwareAdmittedEvconSkippedResourceCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedEvconSkippedCurrentDraft FirmwareAdmittedEvconSkippedObservedCurrentDraft

/- SOURCE_ONLY. Exactly the original skipped resource constructor's five
premises and its two recursive original goal-pairs. Resource annotations and
reserve are retained, and the predicate semantics is derived from its budget. -/
theorem compatible_runtime_evcon_resource_skipped_original_goal_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {policy : AssemblyConcrete.StackPolicy} {limit : Nat}
    {input middle output : AssemblyConcrete.RuntimeEvalState}
    {clauses clause rest test payload environment ignored tail result : Ptr}
    {firstEvents secondEvents : List BiosEvent} {predicateReserve tailReserve : Nat}
    (clausesCell : AssemblyLisp.fetch input.eval clauses=some (clause,rest))
    (clauseCell : AssemblyLisp.fetch input.eval clause=some (test,payload))
    (predicateBudget : RuntimeEvalResourceBudget policy limit input test environment
      middle (.atom 0) firstEvents predicateReserve)
    (currentTail : AssemblyLisp.fetch middle.eval clauses=some (ignored,tail))
    (tailBudget : RuntimeEvconResourceBudget policy limit middle tail environment
      output result secondEvents tailReserve)
    (predicateGoals :
      AdmittedRuntimeEvalFirstReturnGoal Compatible Protected input middle limit
        predicateReserve test environment (.atom 0) firstEvents ∧
      AdmittedRuntimeEvalObservedGoal Compatible Protected input middle limit
        predicateReserve test environment (.atom 0) firstEvents)
    (tailGoals :
      AdmittedRuntimeEvconFirstReturnGoal Compatible Protected middle output limit
        tailReserve tail environment result secondEvents ∧
      AdmittedRuntimeEvconObservedGoal Compatible Protected middle output limit
        tailReserve tail environment result secondEvents) :
    AdmittedRuntimeEvconFirstReturnGoal Compatible Protected input output limit
      (AssemblyConcrete.evconStackReserve predicateReserve tailReserve)
      clauses environment result (firstEvents++secondEvents) ∧
    AdmittedRuntimeEvconObservedGoal Compatible Protected input output limit
      (AssemblyConcrete.evconStackReserve predicateReserve tailReserve)
      clauses environment result (firstEvents++secondEvents) := by
  have predicateRun := runtime_eval_resource_budget_semantics predicateBudget
  exact ⟨admitted_evcon_skipped_original_first_goal transport clausesCell clauseCell
      predicateRun currentTail predicateGoals.1 tailGoals.1,
    admitted_evcon_skipped_original_observed_goal transport clausesCell clauseCell
      predicateRun currentTail predicateGoals.2 tailGoals.2⟩

end SectorLisp.X86.FirmwareAdmittedEvconSkippedResourceCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedEvconSkippedResourceCurrentDraft.compatible_runtime_evcon_resource_skipped_original_goal_pair
