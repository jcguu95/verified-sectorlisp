import SectorLisp.X86.EvlisProcedureCompose
import SectorLisp.X86.EvlisDispatchFrames
import SectorLisp.X86.BiosExecution
import SectorLisp.AssemblyCarFirstAtomicFrame
import SectorLisp.AssemblyCarFirstErasure

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

/-- Actual nonempty continuation, including both CALL instructions and Cons.
The child executions carry their own finite firmware counts and exact worlds.
This is a recursive composition case, not an assertion of either child IH. -/
theorem evlis_nonempty_bios_continuation
    {input middle final : AssemblyLisp.EvalState} {before : State}
    {items head tail headValue tailValues : Ptr} {firstEvents secondEvents : List BiosEvent}
    (rep : EvalMemoryRep input before)
    (itemsCell : AssemblyLisp.fetch input items = some (head,tail))
    (itemsWord : before.regs .di = encodePtr items)
    (bx : before.regs .bx = 2) (loaded : RuntimeCodeLoaded before) (entry : before.ip = 227)
    (cs : before.segments .cs = 0x7c0) (ss : before.segments .ss = 0x7c0)
    (lower : 516 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1 < 32768)
    (inputAtomicBelow : ∀ symbol car cdr, input.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-4)
    (headAtomicBelow : ∀ symbol car cdr, middle.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-4)
    (room : final.data.next+1 < 8192)
    (headMachine : ∀ headEntry : State,
      EvlisHeadPre input before headEntry items head tail →
      ∃ (headSteps : Nat) (headReturned : State),
        BiosExecution headSteps headEntry headReturned input.world middle.world firstEvents ∧
        EvalProcedurePost input middle headEntry headReturned headValue)
    (tailMachine : ∀ headReturned : State,
      EvlisHeadReturnPost input middle before headReturned tail headValue →
      EvlisTailPre middle headReturned (evlisTailPrep3 headReturned) tail headValue →
      ∃ (tailSteps : Nat) (tailReturned : State),
        BiosExecution tailSteps (evlisTailPrep3 headReturned) tailReturned middle.world final.world secondEvents ∧
        EvlisProcedurePost middle final (evlisTailPrep3 headReturned) tailReturned tailValues) :
    ∃ (headSteps tailSteps : Nat) (out : State),
      BiosExecution (3+(headSteps+(3+(tailSteps+7)))) before out input.world final.world
        (firstEvents++secondEvents) ∧
      EvlisProcedurePost input (AssemblyLisp.alloc final headValue tailValues) before out (.cell final.data.next) := by
  have setup := evlis_head_entry rep itemsCell itemsWord bx loaded entry cs ss lower upper inputAtomicBelow
  have prep := evlis_prep_execution rep.heap loaded entry cs ss lower upper
  have prepBios := bios_execution_base_steps
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift prep.1)) input.world
  obtain ⟨headSteps,headReturned,headBios,headCallee⟩ := headMachine (evlisPrep3 before) setup.2.1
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
  have tailPrep := evlis_tail_prep_execution headPost.representation.heap headPost.code headPost.entry
    headCs headSs headLower headUpper
  have tailPrepBios := bios_execution_base_steps
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift tailPrep.1)) middle.world
  obtain ⟨tailSteps,tailReturned,tailBios,tailCallee⟩ := tailMachine headReturned headPost tailSetup.2.1
  have remainderPost := evlis_remainder_return_bridge tailSetup.2.1 tailCallee
    headPost.entry headSs headLower headUpper
  have cons := evlis_remainder_to_cons tailSetup.2.1 tailCallee headPost.entry headBx
    headCs headSs headLower headUpper room
  have consBios := bios_execution_base_steps
    (RuntimeCore.base_steps_lift (LogicCore.base_steps_lift cons.1)) final.world
  have combined := bios_execution_append prepBios
    (bios_execution_append headBios
      (bios_execution_append tailPrepBios (bios_execution_append tailBios consBios)))
  refine ⟨headSteps,tailSteps,evlisCons tailReturned,?_,
    evlis_nonempty_procedure_post headPost remainderPost cons.2.2.1 lower upper⟩
  simpa only [List.nil_append,List.append_nil] using combined

/-- From real entry223: dispatch, both child executions, and Cons preserve
ordered BIOS events and realize the car-first semantic rule. Firmware counts
are obtained from the children rather than fixed for all architecture traces. -/
theorem evlis_car_first_bios_of_callees (effects : AssemblyLisp.PrimitiveEffects)
    (frameLaws : AssemblyLisp.PrimitiveAtomicFrameLaw effects)
    {input middle final : AssemblyLisp.EvalState} {before : State}
    {items head tail environment headValue tailValues : Ptr}
    {firstEvents secondEvents : List BiosEvent}
    (rep : EvalMemoryRep input before)
    (itemsCell : AssemblyLisp.fetch input items = some (head,tail))
    (itemsBound : PtrInHeap input.data.next items) (nonNil : items ≠ .atom 0)
    (itemsWord : before.regs .di = encodePtr items)
    (bx : before.regs .bx = 2) (loaded : RuntimeCodeLoaded before) (entry : before.ip = 223)
    (cs : before.segments .cs = 0x7c0) (ss : before.segments .ss = 0x7c0)
    (lower : 516 ≤ (before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1 < 32768)
    (inputAtomicBelow : ∀ symbol car cdr, input.atomicFields symbol = some (car,cdr) →
      symbol+3 < (before.regs .sp).toNat-4)
    (room : final.data.next+1 < 8192)
    (headEval : AssemblyLisp.CarFirst.Eval effects input head environment middle headValue firstEvents)
    (tailEval : AssemblyLisp.CarFirst.Evlis effects middle tail environment final tailValues secondEvents)
    (headMachine : ∀ headEntry : State,
      EvlisHeadPre input (evlisDispatch false before) headEntry items head tail →
      ∃ (headSteps : Nat) (headReturned : State),
        BiosExecution headSteps headEntry headReturned input.world middle.world firstEvents ∧
        EvalProcedurePost input middle headEntry headReturned headValue)
    (tailMachine : ∀ headReturned : State,
      EvlisHeadReturnPost input middle (evlisDispatch false before) headReturned tail headValue →
      EvlisTailPre middle headReturned (evlisTailPrep3 headReturned) tail headValue →
      ∃ (tailSteps : Nat) (tailReturned : State),
        BiosExecution tailSteps (evlisTailPrep3 headReturned) tailReturned middle.world final.world secondEvents ∧
        EvlisProcedurePost middle final (evlisTailPrep3 headReturned) tailReturned tailValues) :
    ∃ (headSteps tailSteps : Nat) (out : State),
      BiosExecution (2+(3+(headSteps+(3+(tailSteps+7))))) before out input.world final.world
        (firstEvents++secondEvents) ∧
      ArchitectureCore.Steps (2+(3+(headSteps+(3+(tailSteps+7))))) before out ∧
      EvlisProcedurePost input (AssemblyLisp.alloc final headValue tailValues) before out (.cell final.data.next) ∧
      AssemblyLisp.CarFirst.Evlis effects input items environment (AssemblyLisp.alloc final headValue tailValues)
        (.cell final.data.next) (firstEvents++secondEvents) := by
  have nilBound : PtrInHeap input.data.next (.atom 0) := by change (0 : Nat) < 32768; decide
  have nonzero : before.regs .di ≠ 0 := by
    intro zero
    apply nonNil
    apply encodePtr_injective rep.heap.capacity itemsBound nilBound
    rw [show (0 : Word) = BitVec.ofNat 16 0 from by decide] at zero
    simpa only [encodePtr] using itemsWord.symm.trans zero
  have frame := evlis_dispatch_frame false before
  have transfer := evlis_dispatch_tail_frame rep loaded false
  have zeroFalse : (evlisTest false before).flags.zero = false := by
    cases flag : (evlisTest false before).flags.zero with
    | false => rfl
    | true => exact False.elim (nonzero ((evlis_test_zero false before).mp flag))
  have target : (evlisDispatch false before).ip = 227 := by
    rw [evlis_dispatch_ip false entry,zeroFalse]
    rfl
  have dispatchLower : 516 ≤ ((evlisDispatch false before).regs .sp).toNat := by
    rw [congrFun frame.registers .sp]
    exact lower
  have dispatchUpper : ((evlisDispatch false before).regs .sp).toNat+1 < 32768 := by
    rw [congrFun frame.registers .sp]
    exact upper
  have inputBelow : ∀ symbol car cdr, input.atomicFields symbol = some (car,cdr) →
      symbol+3 < ((evlisDispatch false before).regs .sp).toNat-4 := by
    intro symbol car cdr found
    rw [congrFun frame.registers .sp]
    exact inputAtomicBelow symbol car cdr found
  have atomicFrame := AssemblyLisp.CarFirst.eval_atomic_fields frameLaws headEval
  have headBelow : ∀ symbol car cdr, middle.atomicFields symbol = some (car,cdr) →
      symbol+3 < ((evlisDispatch false before).regs .sp).toNat-4 := by
    intro symbol car cdr found
    rw [atomicFrame] at found
    exact inputBelow symbol car cdr found
  have testCode : RuntimeCodeLoaded (evlisTest false before) := loaded
  have dispatchRuntime : RuntimeCore.Steps 2 before (evlisDispatch false before) :=
    .succ ⟨false,evlis_site_step loaded .test entry false⟩
      (.succ ⟨false,evlis_site_step testCode .empty (evlis_test_ip false entry) false⟩ (.zero _))
  obtain ⟨headSteps,tailSteps,out,bodyBios,bodyPost⟩ := evlis_nonempty_bios_continuation
    transfer.representation itemsCell ((congrFun frame.registers .di).trans itemsWord)
    ((congrFun frame.registers .bx).trans bx) transfer.code target
    ((congrFun frame.segments .cs).trans cs) ((congrFun frame.segments .ss).trans ss)
    dispatchLower dispatchUpper inputBelow headBelow room headMachine tailMachine
  have combined := bios_execution_append (bios_execution_base_steps dispatchRuntime input.world) bodyBios
  have wholeBios : BiosExecution (2+(3+(headSteps+(3+(tailSteps+7))))) before out
      input.world final.world (firstEvents++secondEvents) := by
    simpa only [List.nil_append] using combined
  exact ⟨headSteps,tailSteps,out,wholeBios,bios_execution_steps wholeBios,
    evlis_dispatch_post_compose rep loaded false bodyPost upper,
    AssemblyLisp.CarFirst.Evlis.cons nonNil itemsCell headEval tailEval⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_nonempty_bios_continuation
#print axioms SectorLisp.X86.evlis_car_first_bios_of_callees
