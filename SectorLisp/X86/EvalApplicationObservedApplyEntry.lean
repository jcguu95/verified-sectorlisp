import SectorLisp.X86.BiosUntilFullCpuHead
import SectorLisp.X86.RuntimeUniformApplicationBios

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Actual XCHG435/POP436/CALL437 retain the same first-stop remainder.
POP temporarily raises SP by two bytes; its no-wrap bound and the outer
ceiling are checked before CALL rewrites the consumed saved-function slot. -/
theorem eval_apply_prep_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=435)
    (upper : (before.regs .sp).toNat+3<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (evalApplyPrep3 before) actual world after events := by
  have firstCode : RuntimeCodeLoaded (evalApplyPrep1 before) := code
  have secondCode : RuntimeCodeLoaded (evalApplyPrep2 before) := firstCode
  have ips : (evalApplyPrep1 before).ip=436 ∧ (evalApplyPrep2 before).ip=437 := by
    eval_apply_prep_simp
    rw [entry]
    decide
  have first : FullCore.step before=some (evalApplyPrep1 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.xchgReg .ax .si))
      (length := 1) code 435 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (evalApplyPrep1 before)=some (evalApplyPrep2 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.pop .ax))
      (length := 1) firstCode 436 1 ips.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have third : FullCore.step (evalApplyPrep2 before)=some (evalApplyPrep3 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 65430)))
      (length := 3) secondCode 437 3 ips.2 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have firstSp : (evalApplyPrep1 before).regs .sp=before.regs .sp := rfl
  have secondSp : (evalApplyPrep2 before).regs .sp=before.regs .sp+2 := by
    eval_apply_prep_simp
  have secondNat : ((evalApplyPrep2 before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [secondSp]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have wordBound := (before.regs .sp).isLt
    omega
  obtain ⟨count1,cost1,tail1⟩ := bios_until_full_cpu_head first (excluded _ (by omega)) observed
  obtain ⟨count2,cost2,tail2⟩ := bios_until_full_cpu_head second
    (excluded _ (by rw [firstSp]; omega)) tail1
  obtain ⟨remaining,cost3,tail3⟩ := bios_until_full_cpu_head third
    (excluded _ (by rw [secondNat]; exact bounded)) tail2
  exact ⟨remaining,by omega,tail3⟩

/-- A derived actual Evlis return and full concrete Evlis semantics provide
the real uniform Apply334 entry. Shared application room derives the temporary
POP ceiling, the six-byte child reserve and atomic separation. CALL's actual
lower-frame store preserves full runtime names/spare. No Apply completion or
desired child entry is a premise; the original actual remainder is retained. -/
theorem runtime_eval_application_observed_apply_entry {halt : State → Prop}
    {policy : AssemblyConcrete.StackPolicy}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {before returned actual : State}
    {limit evlisReserve applyReserve ceiling count : Nat} {function arguments environment values result : Ptr}
    {firstEvents : List BiosEvent} {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeCallPre input before limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve) environment)
    (evlisRun : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (returnedPost : EvalApplicationEvlisReturnPost input.eval middle.eval before returned function values environment)
    (returnedRep : RuntimeSpareRep middle returned limit)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count returned actual world after events) :
    ∃ remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (evalApplyPrep3 returned) actual world after events ∧
      EvalApplyPre middle.eval returned (evalApplyPrep3 returned) function values environment input.eval.data.next ∧
      RuntimeApplyEntry middle (evalApplyPrep3 returned) limit applyReserve function values environment := by
  have bounds := AssemblyConcrete.application_stack_reserve_bounds policy current result evlisReserve applyReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 8) (by omega)
  have firstNat : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have secondNat : (before.regs .sp-2-2).toNat=(before.regs .sp-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2) 2 (by rw [firstNat]; have lower := floor.1; omega)
  have thirdNat : (before.regs .sp-2-2-2).toNat=(before.regs .sp-2-2).toNat-2 :=
    word_decrement_toNat (before.regs .sp-2-2) 2 (by rw [secondNat,firstNat]; have lower := floor.1; omega)
  have returnedNat : (returned.regs .sp).toNat=(before.regs .sp).toNat-6 := by
    rw [returnedPost.stack,thirdNat,secondNat,firstNat]
    omega
  have returnedCs := (congrFun returnedPost.segments .cs).trans parent.cs
  have returnedSs := (congrFun returnedPost.segments .ss).trans parent.ss
  have returnedLower : 512≤(returned.regs .sp).toNat := by
    rw [returnedNat]
    have lower := floor.1
    omega
  have returnedUpper : (returned.regs .sp).toNat+5<32768 := by
    rw [returnedNat]
    have upper := parent.room.upper
    omega
  have actualBound : (returned.regs .sp).toNat+2≤ceiling := by
    rw [returnedNat]
    have lower := floor.1
    omega
  obtain ⟨remaining,cost,tail⟩ := eval_apply_prep_bounded_until returnedPost.code returnedPost.entry
    (by omega) actualBound excluded observed
  have atomicBelow : ∀ symbol car cdr, middle.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(returned.regs .sp).toNat := by
    intro symbol car cdr found
    rw [AssemblyConcrete.evlis_atomic_fields evlisRun] at found
    have separate := floor.2.2 symbol car cdr found
    rw [returnedNat]
    omega
  have setup := eval_apply_entry returnedPost.representation returnedPost.savedFunction returnedPost.valuesWord
    returnedPost.environmentWord returnedPost.functionBound returnedPost.valuesBound returnedPost.environmentBound
    returnedPost.savedMark returnedPost.savedEnvironment returnedPost.code returnedPost.entry
    returnedCs returnedSs returnedLower returnedUpper atomicBelow
  have applyFloor : limit<(returned.regs .sp).toNat := by
    rw [returnedNat]
    have separate := floor.2.1
    omega
  have frame := eval_apply_prep_runtime_lower_frame returnedPost.entry returnedRep.runtime.evaluation.heap.ds
    returnedSs returnedLower (by omega) returnedRep.spare.bounded applyFloor
  have childRep := runtime_lower_frame_rep (output := middle) returnedRep setup.2.1.representation rfl rfl frame
  have child := application_apply_post_runtime_call_entry parent evlisRun childRep returnedPost setup.2.1
  exact ⟨remaining,cost,tail,setup.2.1,child⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_apply_prep_bounded_until
#print axioms SectorLisp.X86.runtime_eval_application_observed_apply_entry
