import SectorLisp.X86.EvalApplicationCalls
import SectorLisp.X86.EvalGcProcedureBudget

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem continuation_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ArchitectureCore.Steps.succ instruction (ih second)

private theorem continuation_split {n m : Nat} {before out : State}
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

private theorem continuation_decrement (value : Word) (lower : 2 ≤ value.toNat) :
    (value-2).toNat = value.toNat-2 :=
  word_decrement_toNat value 2 lower

/-- The actual continuation429 now composes all setup, real Evlis/Apply
callee traces and the entire GC tail through return to the original caller.
The successful car-first copier result is derived once from logical heap
validity/representation, independently of the admitted machine output state.
Every complete architectural run uses the same derived budget and returns
that represented result/frame. Both genuine recursive machine IHs remain
explicit; the ten-instruction dispatch and general I/O proof are separate. -/
theorem eval_application_continuation_refines (effects : AssemblyLisp.PrimitiveEffects)
    {input middle current : AssemblyLisp.EvalState} {before : State}
    {function arguments values environment result : Ptr} {firstEvents secondEvents : List BiosEvent}
    {evlisSteps applySteps symbolEnd : Nat} {v : Value}
    (rep : EvalMemoryRep input before)
    (functionWord : before.regs .ax = encodePtr function)
    (argumentWord : before.regs .di = encodePtr arguments)
    (environmentWord : before.regs .dx = encodePtr environment)
    (functionBound : PtrInHeap input.data.next function)
    (argumentBound : PtrInHeap input.data.next arguments)
    (environmentBound : PtrInHeap input.data.next environment)
    (loaded : RuntimeCodeLoaded before) (entry : before.ip = 429)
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
    ∃ (r : CopyResult) (out : State),
      let heap := C.compactHeap r.heap input.data.next current.data.next (r.next-current.data.next)
      let next := input.data.next+(r.next-current.data.next)
      let relocated := mapPtr (C.renumber input.data.next current.data.next) r.root
      copy current.data.heap input.data.next (v.depth+1) current.data.heap current.data.next result = some r ∧
      ArchitectureCore.Steps ((4+(evlisSteps+(3+applySteps)))+(23+23*(r.next-current.data.next))) before out ∧
      EvalProcedurePost input (AssemblyLisp.collect current heap next) before out relocated ∧
      PtrInHeap next environment ∧ Represents heap relocated v ∧
      C.HeapCollect input.data.next current.data.heap current.data.next result heap next relocated ∧
      (∀ actual,
        ArchitectureCore.Steps ((4+(evlisSteps+(3+applySteps)))+(23+23*(r.next-current.data.next))) before actual →
        EvalProcedurePost input (AssemblyLisp.collect current heap next) before actual relocated) := by
  obtain ⟨gcEntry,callRun,gcPre,allCalls⟩ := eval_application_calls_to_gc effects rep
    functionWord argumentWord environmentWord functionBound argumentBound environmentBound
    loaded entry cs ss lower upper inputAtomicBelow middleAtomicBelow evlisEval applyEval evlisMachine applyMachine
  obtain ⟨r,copied,copiedLower,copiedUpper,fresh⟩ := copy_complete value valid.fresh gcPre.heapOrder
    (show v.depth < v.depth+1 from by omega)
  have remaining : ∀ st : State,
      EvalApplicationGcPre input current before st result environment →
      ∃ out : State,
        let heap := C.compactHeap r.heap input.data.next current.data.next (r.next-current.data.next)
        let next := input.data.next+(r.next-current.data.next)
        let relocated := mapPtr (C.renumber input.data.next current.data.next) r.root
        ArchitectureCore.Steps (23+23*(r.next-current.data.next)) st out ∧
        EvalProcedurePost input (AssemblyLisp.collect current heap next) before out relocated ∧
        PtrInHeap next environment ∧ Represents heap relocated v ∧
        C.HeapCollect input.data.next current.data.heap current.data.next result heap next relocated ∧
        (∀ actual, ArchitectureCore.Steps (23+23*(r.next-current.data.next)) st actual →
          EvalProcedurePost input (AssemblyLisp.collect current heap next) before actual relocated) := by
    intro st pre
    have first := continuation_decrement (before.regs .sp) (by omega)
    have second := continuation_decrement (before.regs .sp-2) (by rw [first]; omega)
    have actualStack : (st.regs .sp).toNat = (before.regs .sp).toNat-4 := by
      rw [pre.stack,second,first]
      omega
    exact eval_application_gc_uniform_procedure copied pre valid value cs ss es bx forward lower
      (by rw [actualStack]; omega) (by rw [actualStack]; omega) capacity fields
      (by rw [actualStack]; omega)
  obtain ⟨out,gcRun,post,environmentLive,tree,logical,allGc⟩ := remaining gcEntry gcPre
  refine ⟨r,out,copied,continuation_append callRun gcRun,post,environmentLive,tree,logical,?_⟩
  intro actual observed
  obtain ⟨actualEntry,observedCalls,observedGc⟩ :=
    continuation_split (n := 4+(evlisSteps+(3+applySteps)))
      (m := 23+23*(r.next-current.data.next)) observed
  obtain ⟨_,_,_,_,_,_,allRemaining⟩ := remaining actualEntry (allCalls actualEntry observedCalls)
  exact allRemaining actual observedGc

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_application_continuation_refines
