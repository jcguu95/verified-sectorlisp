import SectorLisp.X86.EvalApplyBridge

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem application_calls_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ArchitectureCore.Steps.succ instruction (ih second)

private theorem application_calls_split {n m : Nat} {before out : State}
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

/-- The actual application continuation at429 joins its four setup stores,
a genuine recursive Evlis machine theorem, the three Apply setup instructions,
and a genuine recursive Apply machine theorem. Every admitted complete trace
reaches GC440 with the original mark, environment and caller words preserved.
This is the call-composition case, not a full Eval theorem: the ten-instruction
dispatch and the already separate actual GC tail still require composition.
Both recursive machine hypotheses/common budgets remain explicit. -/
theorem eval_application_calls_to_gc (effects : AssemblyLisp.PrimitiveEffects)
    {input middle current : AssemblyLisp.EvalState} {before : State}
    {function arguments values environment result : Ptr} {firstEvents secondEvents : List BiosEvent}
    {evlisSteps applySteps : Nat}
    (rep : EvalMemoryRep input before)
    (functionWord : before.regs .ax = encodePtr function)
    (argumentWord : before.regs .di = encodePtr arguments)
    (environmentWord : before.regs .dx = encodePtr environment)
    (functionBound : PtrInHeap input.data.next function)
    (argumentBound : PtrInHeap input.data.next arguments)
    (environmentBound : PtrInHeap input.data.next environment)
    (loaded : RuntimeCodeLoaded before) (entry : before.ip = 429)
    (cs : before.segments .cs = 0x7c0) (ss : before.segments .ss = 0x7c0)
    (lower : 520 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1 < 32768)
    (inputAtomicBelow : ∀ symbol car cdr, input.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-8)
    (middleAtomicBelow : ∀ symbol car cdr, middle.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-6)
    (evlisEval : AssemblyLisp.Evlis effects input arguments environment middle values firstEvents)
    (applyEval : AssemblyLisp.Apply effects middle function values environment current result secondEvents)
    (evlisMachine : ∀ evlisEntry : State,
      EvalApplicationEvlisPre input before evlisEntry function arguments environment →
      ∃ returned : State, ArchitectureCore.Steps evlisSteps evlisEntry returned ∧
        EvlisProcedurePost input middle evlisEntry returned values ∧
        (∀ actual, ArchitectureCore.Steps evlisSteps evlisEntry actual →
          EvlisProcedurePost input middle evlisEntry actual values))
    (applyMachine : ∀ returned : State,
      EvalApplicationEvlisReturnPost input middle before returned function values environment →
      EvalApplyPre middle returned (evalApplyPrep3 returned) function values environment input.data.next →
      ∃ out : State, ArchitectureCore.Steps applySteps (evalApplyPrep3 returned) out ∧
        ApplyProcedurePost middle current (evalApplyPrep3 returned) out result ∧
        (∀ actual, ArchitectureCore.Steps applySteps (evalApplyPrep3 returned) actual →
          ApplyProcedurePost middle current (evalApplyPrep3 returned) actual result)) :
    ∃ out : State, ArchitectureCore.Steps (4+(evlisSteps+(3+applySteps))) before out ∧
      EvalApplicationGcPre input current before out result environment ∧
      (∀ actual, ArchitectureCore.Steps (4+(evlisSteps+(3+applySteps))) before actual →
        EvalApplicationGcPre input current before actual result environment) := by
  have setup := eval_application_evlis_entry rep functionWord argumentWord environmentWord
    functionBound argumentBound environmentBound loaded entry cs ss lower upper inputAtomicBelow
  have prepExact := eval_application_prep_execution rep.heap loaded entry cs ss lower upper
  have remaining : ∀ returned : State,
      EvlisProcedurePost input middle (evalApplicationPrep4 before) returned values →
      ∃ out : State, ArchitectureCore.Steps (3+applySteps) returned out ∧
        EvalApplicationGcPre input current before out result environment ∧
        (∀ actual, ArchitectureCore.Steps (3+applySteps) returned actual →
          EvalApplicationGcPre input current before actual result environment) := by
    intro returned evlisCallee
    have firstPost := eval_application_evlis_return_bridge setup.2.1 evlisCallee
      environmentWord entry ss lower upper
    have firstNat : (before.regs .sp-2).toNat = (before.regs .sp).toNat-2 :=
      word_decrement_toNat (before.regs .sp) 2 (by omega)
    have secondNat : (before.regs .sp-2-2).toNat = (before.regs .sp-2).toNat-2 :=
      word_decrement_toNat (before.regs .sp-2) 2 (by rw [firstNat]; omega)
    have thirdNat : (before.regs .sp-2-2-2).toNat = (before.regs .sp-2-2).toNat-2 :=
      word_decrement_toNat (before.regs .sp-2-2) 2 (by rw [secondNat,firstNat]; omega)
    have returnedNat : (returned.regs .sp).toNat = (before.regs .sp).toNat-6 := by
      rw [firstPost.stack,thirdNat,secondNat,firstNat]
      omega
    have returnedCs := (congrFun firstPost.segments .cs).trans cs
    have returnedSs := (congrFun firstPost.segments .ss).trans ss
    have returnedLower : 512 ≤ (returned.regs .sp).toNat := by rw [returnedNat]; omega
    have returnedUpper : (returned.regs .sp).toNat+3 < 32768 := by rw [returnedNat]; omega
    have applySetup := eval_application_evlis_to_apply setup.2.1 evlisCallee environmentWord
      entry cs ss lower upper middleAtomicBelow
    have applyExact := eval_apply_prep_execution firstPost.representation.heap firstPost.code
      firstPost.entry returnedCs returnedSs returnedLower returnedUpper
    obtain ⟨out,applyTrace,applyCallee,allApply⟩ := applyMachine returned firstPost applySetup.2.1
    refine ⟨out,application_calls_append applySetup.1 applyTrace,
      eval_application_apply_return_bridge firstPost applySetup.2.1 applyCallee
        environmentWord environmentBound ss lower upper,?_⟩
    intro actual observed
    obtain ⟨actualEntry,observedPrep,observedApply⟩ :=
      application_calls_split (n := 3) (m := applySteps) observed
    have same := applyExact.2.2.2.2.2 actualEntry observedPrep
    subst actualEntry
    exact eval_application_apply_return_bridge firstPost applySetup.2.1
      (allApply actual observedApply) environmentWord environmentBound ss lower upper
  obtain ⟨returned,evlisTrace,evlisCallee,allEvlis⟩ := evlisMachine (evalApplicationPrep4 before) setup.2.1
  obtain ⟨out,restTrace,gcPre,allRest⟩ := remaining returned evlisCallee
  refine ⟨out,application_calls_append setup.1 (application_calls_append evlisTrace restTrace),gcPre,?_⟩
  intro actual observed
  obtain ⟨actualEntry,observedPrep,observedCalls⟩ :=
    application_calls_split (n := 4) (m := evlisSteps+(3+applySteps)) observed
  have same := prepExact.2.2.2.2.2 actualEntry observedPrep
  subst actualEntry
  obtain ⟨actualReturned,observedEvlis,observedRest⟩ :=
    application_calls_split (n := evlisSteps) (m := 3+applySteps) observedCalls
  obtain ⟨_,_,_,allActualRest⟩ := remaining actualReturned (allEvlis actualReturned observedEvlis)
  exact allActualRest actual observedRest

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_application_calls_to_gc
