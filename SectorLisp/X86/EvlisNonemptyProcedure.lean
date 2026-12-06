import SectorLisp.X86.EvlisProcedureCompose
import SectorLisp.X86.EvlisDispatchFrames

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

private theorem evlis_nonempty_append {n m : Nat} {before middle out : State}
    (first : ArchitectureCore.Steps n before middle) (second : ArchitectureCore.Steps m middle out) :
    ArchitectureCore.Steps (n+m) before out := by
  induction first with
  | zero initial => simpa only [Nat.zero_add] using second
  | succ instruction tail ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ArchitectureCore.Steps.succ instruction (ih second)

private theorem evlis_nonempty_split {n m : Nat} {before out : State}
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

/-- Conditional machine-induction case for nonempty Evlis after TEST/JZ.
The actual prefix at227, recursive calls and Cons suffix give a real complete
trace and its original caller post for every admitted execution. Both recursive
machine theorems and their common budgets are explicit premises, not conclusions
of this composition lemma. Output atomic-address separation is an independent
resource condition; logical child liveness does not discharge it. This starts at
227, so the initial two dispatch instructions still require their own wrapper.
READ/PRINT world execution and the full mutual induction remain separate. -/
theorem evlis_nonempty_continuation_of_callees (effects : AssemblyLisp.PrimitiveEffects)
    {input middle final : AssemblyLisp.EvalState} {before : State}
    {items head tail environment headValue tailValues : Ptr}
    {firstEvents secondEvents : List BiosEvent} {headSteps tailSteps : Nat}
    (rep : EvalMemoryRep input before)
    (itemsCell : AssemblyLisp.fetch input items = some (head,tail))
    (nonNil : items ≠ .atom 0)
    (itemsWord : before.regs .di = encodePtr items)
    (environmentWord : before.regs .dx = encodePtr environment)
    (bx : before.regs .bx = 2) (loaded : RuntimeCodeLoaded before) (entry : before.ip = 227)
    (cs : before.segments .cs = 0x7c0) (ss : before.segments .ss = 0x7c0)
    (lower : 516 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1 < 32768)
    (inputAtomicBelow : ∀ symbol car cdr, input.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-4)
    (headAtomicBelow : ∀ symbol car cdr, middle.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-4)
    (room : final.data.next+1 < 8192)
    (headEval : AssemblyLisp.Eval effects input head environment middle headValue firstEvents)
    (tailEval : AssemblyLisp.Evlis effects middle tail environment final tailValues secondEvents)
    (headMachine : ∀ headEntry : State,
      EvlisHeadPre input before headEntry items head tail →
      ∃ headReturned : State, ArchitectureCore.Steps headSteps headEntry headReturned ∧
        EvalProcedurePost input middle headEntry headReturned headValue ∧
        (∀ actual, ArchitectureCore.Steps headSteps headEntry actual →
          EvalProcedurePost input middle headEntry actual headValue))
    (tailMachine : ∀ headReturned : State,
      EvlisHeadReturnPost input middle before headReturned tail headValue →
      EvlisTailPre middle headReturned (evlisTailPrep3 headReturned) tail headValue →
      ∃ tailReturned : State,
        ArchitectureCore.Steps tailSteps (evlisTailPrep3 headReturned) tailReturned ∧
        EvlisProcedurePost middle final (evlisTailPrep3 headReturned) tailReturned tailValues ∧
        (∀ actual, ArchitectureCore.Steps tailSteps (evlisTailPrep3 headReturned) actual →
          EvlisProcedurePost middle final (evlisTailPrep3 headReturned) actual tailValues)) :
    ∃ out : State,
      ArchitectureCore.Steps (3+(headSteps+(3+(tailSteps+7)))) before out ∧
      EvlisProcedurePost input (AssemblyLisp.alloc final headValue tailValues) before out (.cell final.data.next) ∧
      AssemblyLisp.Evlis effects input items environment (AssemblyLisp.alloc final headValue tailValues)
        (.cell final.data.next) (firstEvents++secondEvents) ∧
      (∀ actual, ArchitectureCore.Steps (3+(headSteps+(3+(tailSteps+7)))) before actual →
        EvlisProcedurePost input (AssemblyLisp.alloc final headValue tailValues) before actual (.cell final.data.next)) := by
  have setup := evlis_head_entry rep itemsCell itemsWord bx loaded entry cs ss lower upper inputAtomicBelow
  have prepExact := evlis_prep_execution rep.heap loaded entry cs ss lower upper
  have remaining : ∀ headReturned : State,
      EvalProcedurePost input middle (evlisPrep3 before) headReturned headValue →
      ∃ out : State, ArchitectureCore.Steps (3+(tailSteps+7)) headReturned out ∧
        EvlisProcedurePost input (AssemblyLisp.alloc final headValue tailValues) before out (.cell final.data.next) ∧
        (∀ actual, ArchitectureCore.Steps (3+(tailSteps+7)) headReturned actual →
          EvlisProcedurePost input (AssemblyLisp.alloc final headValue tailValues) before actual (.cell final.data.next)) := by
    intro headReturned headCallee
    have headPost := evlis_head_return_bridge setup.2.1 headCallee entry ss lower upper
    have headNat : (headReturned.regs .sp).toNat = (before.regs .sp).toNat-2 := by
      rw [headPost.stack]
      exact word_decrement_toNat (before.regs .sp) 2 (by omega)
    have headLower : 514 ≤ (headReturned.regs .sp).toNat := by rw [headNat]; omega
    have headUpper : (headReturned.regs .sp).toNat+3 < 32768 := by rw [headNat]; omega
    have headCs := (congrFun headPost.segments .cs).trans cs
    have headSs := (congrFun headPost.segments .ss).trans ss
    have headBx := headPost.bx.trans bx
    have tailSetup := evlis_head_to_tail_call setup.2.1 headCallee entry cs ss lower upper headAtomicBelow
    have tailExact := evlis_tail_prep_execution headPost.representation.heap headPost.code headPost.entry
      headCs headSs headLower headUpper
    obtain ⟨tailReturned,tailTrace,tailCallee,allTail⟩ := tailMachine headReturned headPost tailSetup.2.1
    have remainderPost := evlis_remainder_return_bridge tailSetup.2.1 tailCallee
      headPost.entry headSs headLower headUpper
    have cons := evlis_remainder_to_cons tailSetup.2.1 tailCallee headPost.entry headBx
      headCs headSs headLower headUpper room
    refine ⟨evlisCons tailReturned,evlis_nonempty_append tailSetup.1 (evlis_nonempty_append tailTrace cons.2.1),
      evlis_nonempty_procedure_post headPost remainderPost cons.2.2.1 lower upper,?_⟩
    intro actual observed
    obtain ⟨actualTailEntry,observedPrep,observedRemainder⟩ :=
      evlis_nonempty_split (n := 3) (m := tailSteps+7) observed
    have sameEntry := tailExact.2.2.2.2.2 actualTailEntry observedPrep
    subst actualTailEntry
    obtain ⟨actualTailReturned,observedTail,observedCons⟩ :=
      evlis_nonempty_split (n := tailSteps) (m := 7) observedRemainder
    have actualCallee := allTail actualTailReturned observedTail
    have actualRemainder := evlis_remainder_return_bridge tailSetup.2.1 actualCallee
      headPost.entry headSs headLower headUpper
    have actualCons := evlis_remainder_to_cons tailSetup.2.1 actualCallee headPost.entry headBx
      headCs headSs headLower headUpper room
    exact evlis_nonempty_procedure_post headPost actualRemainder
      (actualCons.2.2.2 actual observedCons) lower upper
  obtain ⟨headReturned,headTrace,headCallee,allHead⟩ := headMachine (evlisPrep3 before) setup.2.1
  obtain ⟨out,restTrace,post,allRest⟩ := remaining headReturned headCallee
  have logical : AssemblyLisp.Evlis effects input items environment (AssemblyLisp.alloc final headValue tailValues)
      (.cell final.data.next) (firstEvents++secondEvents) :=
    .cons nonNil itemsCell headEval tailEval
  refine ⟨out,evlis_nonempty_append setup.1 (evlis_nonempty_append headTrace restTrace),post,logical,?_⟩
  intro actual observed
  obtain ⟨actualHeadEntry,observedPrep,observedContinuation⟩ :=
    evlis_nonempty_split (n := 3) (m := headSteps+(3+(tailSteps+7))) observed
  have sameEntry := prepExact.2.2.2.2.2 actualHeadEntry observedPrep
  subst actualHeadEntry
  obtain ⟨actualHeadReturned,observedHead,observedRest⟩ :=
    evlis_nonempty_split (n := headSteps) (m := 3+(tailSteps+7)) observedContinuation
  obtain ⟨_,_,_,allActualRest⟩ := remaining actualHeadReturned (allHead actualHeadReturned observedHead)
  exact allActualRest actual observedRest

/-- Complete nonempty Evlis composition from its real entry223, including all
actual TEST AF choices. Its instruction budget is headSteps+tailSteps+15.
The two recursive machine theorems remain explicit induction hypotheses;
this supplies the actual-call composition case, not the whole induction. -/
theorem evlis_nonempty_procedure_of_callees (effects : AssemblyLisp.PrimitiveEffects)
    {input middle final : AssemblyLisp.EvalState} {before : State}
    {items head tail environment headValue tailValues : Ptr}
    {firstEvents secondEvents : List BiosEvent} {headSteps tailSteps : Nat}
    (rep : EvalMemoryRep input before)
    (itemsCell : AssemblyLisp.fetch input items = some (head,tail))
    (itemsBound : PtrInHeap input.data.next items) (nonNil : items ≠ .atom 0)
    (itemsWord : before.regs .di = encodePtr items)
    (environmentWord : before.regs .dx = encodePtr environment)
    (bx : before.regs .bx = 2) (loaded : RuntimeCodeLoaded before) (entry : before.ip = 223)
    (cs : before.segments .cs = 0x7c0) (ss : before.segments .ss = 0x7c0)
    (lower : 516 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1 < 32768)
    (inputAtomicBelow : ∀ symbol car cdr, input.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-4)
    (headAtomicBelow : ∀ symbol car cdr, middle.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-4)
    (room : final.data.next+1 < 8192)
    (headEval : AssemblyLisp.Eval effects input head environment middle headValue firstEvents)
    (tailEval : AssemblyLisp.Evlis effects middle tail environment final tailValues secondEvents)
    (headMachine : ∀ (auxiliary : Bool) (headEntry : State),
      EvlisHeadPre input (evlisDispatch auxiliary before) headEntry items head tail →
      ∃ headReturned : State, ArchitectureCore.Steps headSteps headEntry headReturned ∧
        EvalProcedurePost input middle headEntry headReturned headValue ∧
        (∀ actual, ArchitectureCore.Steps headSteps headEntry actual →
          EvalProcedurePost input middle headEntry actual headValue))
    (tailMachine : ∀ (auxiliary : Bool) (headReturned : State),
      EvlisHeadReturnPost input middle (evlisDispatch auxiliary before) headReturned tail headValue →
      EvlisTailPre middle headReturned (evlisTailPrep3 headReturned) tail headValue →
      ∃ tailReturned : State,
        ArchitectureCore.Steps tailSteps (evlisTailPrep3 headReturned) tailReturned ∧
        EvlisProcedurePost middle final (evlisTailPrep3 headReturned) tailReturned tailValues ∧
        (∀ actual, ArchitectureCore.Steps tailSteps (evlisTailPrep3 headReturned) actual →
          EvlisProcedurePost middle final (evlisTailPrep3 headReturned) actual tailValues)) :
    ∃ out : State,
      ArchitectureCore.Steps (2+(3+(headSteps+(3+(tailSteps+7))))) before out ∧
      EvlisProcedurePost input (AssemblyLisp.alloc final headValue tailValues) before out (.cell final.data.next) ∧
      AssemblyLisp.Evlis effects input items environment (AssemblyLisp.alloc final headValue tailValues)
        (.cell final.data.next) (firstEvents++secondEvents) ∧
      (∀ actual, ArchitectureCore.Steps (2+(3+(headSteps+(3+(tailSteps+7))))) before actual →
        EvlisProcedurePost input (AssemblyLisp.alloc final headValue tailValues) before actual (.cell final.data.next)) := by
  have nilBound : PtrInHeap input.data.next (.atom 0) := by change (0 : Nat) < 32768; decide
  have nonzero : before.regs .di ≠ 0 := by
    intro zero
    apply nonNil
    apply encodePtr_injective rep.heap.capacity itemsBound nilBound
    rw [show (0 : Word) = BitVec.ofNat 16 0 from by decide] at zero
    simpa only [encodePtr] using itemsWord.symm.trans zero
  have continuation : ∀ auxiliary : Bool,
      ∃ out : State, ArchitectureCore.Steps (3+(headSteps+(3+(tailSteps+7)))) (evlisDispatch auxiliary before) out ∧
        EvlisProcedurePost input (AssemblyLisp.alloc final headValue tailValues)
          (evlisDispatch auxiliary before) out (.cell final.data.next) ∧
        AssemblyLisp.Evlis effects input items environment (AssemblyLisp.alloc final headValue tailValues)
          (.cell final.data.next) (firstEvents++secondEvents) ∧
        (∀ actual, ArchitectureCore.Steps (3+(headSteps+(3+(tailSteps+7)))) (evlisDispatch auxiliary before) actual →
          EvlisProcedurePost input (AssemblyLisp.alloc final headValue tailValues)
            (evlisDispatch auxiliary before) actual (.cell final.data.next)) := by
    intro auxiliary
    have frame := evlis_dispatch_frame auxiliary before
    have transfer := evlis_dispatch_tail_frame rep loaded auxiliary
    have zeroFalse : (evlisTest auxiliary before).flags.zero = false := by
      cases flag : (evlisTest auxiliary before).flags.zero with
      | false => rfl
      | true => exact False.elim (nonzero ((evlis_test_zero auxiliary before).mp flag))
    have target : (evlisDispatch auxiliary before).ip = 227 := by
      rw [evlis_dispatch_ip auxiliary entry,zeroFalse]
      rfl
    have dispatchLower : 516 ≤ ((evlisDispatch auxiliary before).regs .sp).toNat := by
      rw [congrFun frame.registers .sp]
      exact lower
    have dispatchUpper : ((evlisDispatch auxiliary before).regs .sp).toNat+1 < 32768 := by
      rw [congrFun frame.registers .sp]
      exact upper
    have inputBelow : ∀ symbol car cdr, input.atomicFields symbol = some (car,cdr) →
        symbol+3 < ((evlisDispatch auxiliary before).regs .sp).toNat-4 := by
      intro symbol car cdr found
      rw [congrFun frame.registers .sp]
      exact inputAtomicBelow symbol car cdr found
    have headBelow : ∀ symbol car cdr, middle.atomicFields symbol = some (car,cdr) →
        symbol+3 < ((evlisDispatch auxiliary before).regs .sp).toNat-4 := by
      intro symbol car cdr found
      rw [congrFun frame.registers .sp]
      exact headAtomicBelow symbol car cdr found
    exact evlis_nonempty_continuation_of_callees effects transfer.representation itemsCell nonNil
      ((congrFun frame.registers .di).trans itemsWord) ((congrFun frame.registers .dx).trans environmentWord)
      ((congrFun frame.registers .bx).trans bx) transfer.code target
      ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss)
      dispatchLower dispatchUpper inputBelow headBelow room headEval tailEval
      (headMachine auxiliary) (tailMachine auxiliary)
  obtain ⟨out,bodyTrace,bodyPost,logical,allBody⟩ := continuation false
  refine ⟨out,evlis_nonempty_append (evlis_dispatch_steps loaded entry false) bodyTrace,
    evlis_dispatch_post_compose rep loaded false bodyPost upper,logical,?_⟩
  intro actual observed
  obtain ⟨actualDispatch,observedDispatch,observedBody⟩ :=
    evlis_nonempty_split (n := 2) (m := 3+(headSteps+(3+(tailSteps+7)))) observed
  obtain ⟨auxiliary,same⟩ := evlis_dispatch_actual loaded entry observedDispatch
  cases same
  obtain ⟨_,_,_,_,allActualBody⟩ := continuation auxiliary
  exact evlis_dispatch_post_compose rep loaded auxiliary (allActualBody actual observedBody) upper

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_nonempty_continuation_of_callees
#print axioms SectorLisp.X86.evlis_nonempty_procedure_of_callees
