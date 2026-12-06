import SectorLisp.X86.EvalApplicationContinuation
import SectorLisp.X86.EvalApplicationEntry

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem application_procedure_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ArchitectureCore.Steps.succ instruction (ih second)

private theorem application_procedure_split {n m : Nat} {before out : State}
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

/-- The actual full application procedure starts at Eval409, takes both
proved non-QUOTE/non-COND branches, executes the Evlis/Apply continuation and
complete car-first GC, and returns the original Eval caller/heap/value frame.
A common result and budget are derived from the successful functional copier,
not from arbitrary language-level HeapCollect-order determinism. Each admitted
full execution recovers its own dispatch AF and callee entries. Both genuine
recursive machine IHs remain explicit; this proves neither the final mutual
induction nor general BIOS/world conformance or retained-C PRINT semantics. -/
theorem eval_application_procedure_refines (effects : AssemblyLisp.PrimitiveEffects)
    {input middle current : AssemblyLisp.EvalState} {before : State}
    {address : Nat} {function arguments values environment result : Ptr} {firstEvents secondEvents : List BiosEvent}
    {evlisSteps applySteps symbolEnd : Nat} {v : Value}
    (rep : EvalMemoryRep input before)
    (cell : AssemblyLisp.fetch input (.cell address) = some (function,arguments))
    (notQuote : function ≠ .atom 12) (notCond : function ≠ .atom 18)
    (expressionWord : before.regs .ax = encodePtr (.cell address))
    (environmentWord : before.regs .dx = encodePtr environment)
    (environmentBound : PtrInHeap input.data.next environment)
    (loaded : RuntimeCodeLoaded before) (entry : before.ip = 409)
    (cs : before.segments .cs = 0x7c0) (ss : before.segments .ss = 0x7c0)
    (es : before.segments .es = 0x7c0) (bx : before.regs .bx = 2)
    (forward : before.flags.direction = false)
    (lower : 520 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1 < 32768)
    (inputAtomicBelow : ∀ symbol car cdr, input.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-8)
    (middleAtomicBelow : ∀ symbol car cdr, middle.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-6)
    (valid : HeapInvariant current.data.heap current.data.next)
    (value : Represents current.data.heap result v)
    (gcStack : 516+4*(v.depth+1) ≤ (before.regs .sp).toNat)
    (capacity : current.data.next+v.cells < 8192)
    (fields : ∀ symbol car cdr, current.atomicFields symbol = some (car,cdr) →
      symbol+3 < symbolEnd ∧ OldPtr input.data.next car ∧ OldPtr input.data.next cdr)
    (symbolFloor : symbolEnd+4+4*(v.depth+1) ≤ (before.regs .sp).toNat)
    (evlisEval : AssemblyLisp.Evlis effects input arguments environment middle values firstEvents)
    (applyEval : AssemblyLisp.Apply effects middle function values environment current result secondEvents)
    (evlisMachine : ∀ applicationEntry : State,
      EvalApplicationEntryPost input before applicationEntry function arguments →
      ∀ evlisEntry : State,
      EvalApplicationEvlisPre input applicationEntry evlisEntry function arguments environment →
      ∃ returned : State, ArchitectureCore.Steps evlisSteps evlisEntry returned ∧
        EvlisProcedurePost input middle evlisEntry returned values ∧
        (∀ actual, ArchitectureCore.Steps evlisSteps evlisEntry actual →
          EvlisProcedurePost input middle evlisEntry actual values))
    (applyMachine : ∀ applicationEntry : State,
      EvalApplicationEntryPost input before applicationEntry function arguments →
      ∀ returned : State,
      EvalApplicationEvlisReturnPost input middle applicationEntry returned function values environment →
      EvalApplyPre middle returned (evalApplyPrep3 returned) function values environment input.data.next →
      ∃ out : State, ArchitectureCore.Steps applySteps (evalApplyPrep3 returned) out ∧
        ApplyProcedurePost middle current (evalApplyPrep3 returned) out result ∧
        (∀ actual, ArchitectureCore.Steps applySteps (evalApplyPrep3 returned) actual →
          ApplyProcedurePost middle current (evalApplyPrep3 returned) actual result)) :
    ∃ (r : CopyResult) (out : State),
      let heap := C.compactHeap r.heap input.data.next current.data.next (r.next-current.data.next)
      let next := input.data.next+(r.next-current.data.next)
      let relocated := mapPtr (C.renumber input.data.next current.data.next) r.root
      copy current.data.heap input.data.next (v.depth+1) current.data.heap current.data.next result = some r ∧
      ArchitectureCore.Steps (10+((4+(evlisSteps+(3+applySteps)))+(23+23*(r.next-current.data.next)))) before out ∧
      EvalProcedurePost input (AssemblyLisp.collect current heap next) before out relocated ∧
      AssemblyLisp.Eval effects input (.cell address) environment (AssemblyLisp.collect current heap next)
        relocated (firstEvents++secondEvents) ∧
      (∀ actual,
        ArchitectureCore.Steps (10+((4+(evlisSteps+(3+applySteps)))+(23+23*(r.next-current.data.next)))) before actual →
        EvalProcedurePost input (AssemblyLisp.collect current heap next) before actual relocated ∧
        AssemblyLisp.Eval effects input (.cell address) environment (AssemblyLisp.collect current heap next)
          relocated (firstEvents++secondEvents)) := by
  have remaining : ∀ applicationEntry : State,
      EvalApplicationEntryPost input before applicationEntry function arguments →
      ∃ (r : CopyResult) (out : State),
        let heap := C.compactHeap r.heap input.data.next current.data.next (r.next-current.data.next)
        let next := input.data.next+(r.next-current.data.next)
        let relocated := mapPtr (C.renumber input.data.next current.data.next) r.root
        copy current.data.heap input.data.next (v.depth+1) current.data.heap current.data.next result = some r ∧
        ArchitectureCore.Steps ((4+(evlisSteps+(3+applySteps)))+(23+23*(r.next-current.data.next))) applicationEntry out ∧
        EvalProcedurePost input (AssemblyLisp.collect current heap next) before out relocated ∧
        AssemblyLisp.Eval effects input (.cell address) environment (AssemblyLisp.collect current heap next)
          relocated (firstEvents++secondEvents) ∧
        (∀ actual,
          ArchitectureCore.Steps ((4+(evlisSteps+(3+applySteps)))+(23+23*(r.next-current.data.next))) applicationEntry actual →
          EvalProcedurePost input (AssemblyLisp.collect current heap next) before actual relocated ∧
          AssemblyLisp.Eval effects input (.cell address) environment (AssemblyLisp.collect current heap next)
            relocated (firstEvents++secondEvents)) := by
    intro applicationEntry entryPost
    have stack : applicationEntry.regs .sp = before.regs .sp :=
      entryPost.frame.registers .sp (by decide) (by decide) (by decide)
    have environment : applicationEntry.regs .dx = before.regs .dx :=
      entryPost.frame.registers .dx (by decide) (by decide) (by decide)
    have actualCs := (congrFun entryPost.frame.segments .cs).trans cs
    have actualSs := (congrFun entryPost.frame.segments .ss).trans ss
    have actualEs := (congrFun entryPost.frame.segments .es).trans es
    have actualBx := (entryPost.frame.registers .bx (by decide) (by decide) (by decide)).trans bx
    obtain ⟨r,out,copied,trace,post,environmentLive,tree,logical,allActual⟩ :=
      eval_application_continuation_refines effects entryPost.representation entryPost.functionWord entryPost.argumentWord
        (environment.trans environmentWord) entryPost.functionBound entryPost.argumentBound environmentBound
        entryPost.code entryPost.entry actualCs actualSs actualEs actualBx (entryPost.frame.direction.trans forward)
        (by rw [stack]; exact lower) (by rw [stack]; exact upper)
        (by intro symbol car cdr found; rw [stack]; exact inputAtomicBelow symbol car cdr found)
        (by intro symbol car cdr found; rw [stack]; exact middleAtomicBelow symbol car cdr found)
        valid value (by rw [stack]; exact gcStack) capacity fields (by rw [stack]; exact symbolFloor)
        evlisEval applyEval (evlisMachine applicationEntry entryPost) (applyMachine applicationEntry entryPost)
    have semantics := AssemblyLisp.Eval.application cell notQuote notCond evlisEval applyEval logical
    refine ⟨r,out,copied,trace,eval_application_entry_post_compose entryPost post upper,semantics,?_⟩
    intro actual observed
    exact ⟨eval_application_entry_post_compose entryPost (allActual actual observed) upper,semantics⟩
  have dispatch := eval_application_dispatch_execution rep cell notQuote notCond expressionWord forward loaded entry false
  obtain ⟨r,out,copied,continuationRun,post,semantics,allContinuation⟩ :=
    remaining (evalCondRun false before) dispatch.2.1
  refine ⟨r,out,copied,application_procedure_append dispatch.1 continuationRun,post,semantics,?_⟩
  intro actual observed
  obtain ⟨actualEntry,observedDispatch,observedContinuation⟩ :=
    application_procedure_split (n := 10)
      (m := (4+(evlisSteps+(3+applySteps)))+(23+23*(r.next-current.data.next))) observed
  have actualDispatch := eval_application_dispatch_actual rep cell notQuote notCond expressionWord forward
    loaded entry observedDispatch
  obtain ⟨actualResult,_,actualCopied,_,_,_,allActualContinuation⟩ := remaining actualEntry actualDispatch
  have same : actualResult = r := Option.some.inj (actualCopied.symm.trans copied)
  subst actualResult
  exact allActualContinuation actual observedContinuation

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_application_procedure_refines
