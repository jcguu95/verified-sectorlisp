import SectorLisp.X86.EvlisNilObservedFirstReturn
import SectorLisp.X86.EvlisUniformRuntimeBios
import SectorLisp.X86.BiosUntilFullCpuHead

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Actual nonempty TEST223/JZ225 retains its AF and guarded remainder.
The actual nonzero DI derives227; both inputs keep original SP. -/
theorem evlis_nonempty_dispatch_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=223) (nonzero : before.regs .di≠0)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ auxiliary remaining, count=2+remaining ∧
      BiosExecutionUntil halt remaining (evlisDispatch auxiliary before) actual world after events ∧
      RuntimeCodeLoaded (evlisDispatch auxiliary before) ∧ EvlisControlFrame before (evlisDispatch auxiliary before) ∧
      (evlisDispatch auxiliary before).ip=227 := by
  obtain ⟨auxiliary,testCount,testCost,testTail⟩ := evlis_until_cpu_head code .test entry
    (excluded _ bounded) observed
  change BiosExecutionUntil halt testCount (evlisTest auxiliary before) actual world after events at testTail
  have testCode : RuntimeCodeLoaded (evlisTest auxiliary before) := code
  have testFrame := evlis_test_frame auxiliary before
  obtain ⟨branchAuxiliary,remaining,branchCost,branchTail⟩ := evlis_until_cpu_head testCode .empty
    (evlis_test_ip auxiliary entry) (excluded _ (by simpa only [congrFun testFrame.registers .sp] using bounded)) testTail
  have fixed : RuntimeCore.execute branchAuxiliary (evlisSiteInstruction .empty) (evlisSiteLength .empty)
      (evlisTest auxiliary before)=evlisDispatch auxiliary before := rfl
  rw [fixed] at branchTail
  have frame := evlis_dispatch_frame auxiliary before
  have dispatchCode : RuntimeCodeLoaded (evlisDispatch auxiliary before) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using code index inside
  have zeroFalse : (evlisTest auxiliary before).flags.zero=false := by
    cases flag : (evlisTest auxiliary before).flags.zero with
    | false => rfl
    | true => exact False.elim (nonzero ((evlis_test_zero auxiliary before).mp flag))
  have dispatchIp : (evlisDispatch auxiliary before).ip=227 := by
    rw [evlis_dispatch_ip auxiliary entry,zeroFalse]
    rfl
  exact ⟨auxiliary,remaining,by omega,branchTail,dispatchCode,frame,dispatchIp⟩

/-- Recover PUSH227/MOV229/CALL231 from the actual first-stop trace. The
saved tail is stored before head Eval; two nonwrapping stack words ensure
all three instruction inputs stay below the caller ceiling. -/
theorem evlis_head_prep_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=227)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (evlisPrep3 before) actual world after events := by
  have layout : StackWordLayout before (before.regs .sp-2) := stack_decrement_layout cs ss 2 (by omega) upper
  have firstCode := push_runtime_loaded code layout (.memory ⟨some .bx,some .di,0,.ds⟩) 2
  have secondCode : RuntimeCodeLoaded (evlisPrep2 before) := firstCode
  have ips : (evlisPrep1 before).ip=229 ∧ (evlisPrep2 before).ip=231 := by
    evlis_prep_simp
    rw [entry]
    decide
  have first : FullCore.step before=some (evlisPrep1 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.memory ⟨some .bx,some .di,0,.ds⟩)))
      (length := 2) code 227 2 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (evlisPrep1 before)=some (evlisPrep2 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.mov (.reg .ax) (.memory ⟨some .di,none,0,.ds⟩)))
      (length := 2) firstCode 229 2 ips.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have third : FullCore.step (evlisPrep2 before)=some (evlisPrep3 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 175)))
      (length := 3) secondCode 231 3 ips.2 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have firstSp : (evlisPrep1 before).regs .sp=before.regs .sp-2 := by evlis_prep_simp
  have secondSp : (evlisPrep2 before).regs .sp=before.regs .sp-2 := by evlis_prep_simp
  have decreased : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  obtain ⟨count1,cost1,tail1⟩ := bios_until_full_cpu_head first (excluded _ bounded) observed
  obtain ⟨count2,cost2,tail2⟩ := bios_until_full_cpu_head second
    (excluded _ (by rw [firstSp,decreased]; omega)) tail1
  obtain ⟨remaining,cost3,tail3⟩ := bios_until_full_cpu_head third
    (excluded _ (by rw [secondSp,decreased]; omega)) tail2
  exact ⟨remaining,by omega,tail3⟩

/-- The actual five-step nonempty prefix supplies complete uniform head
Eval409 input, saved original tail, return234 and full spare representation.
Parent resources are transported through the readonly actual dispatch and
the two actual stores. No head completion or endpoint/count oracle is input. -/
theorem runtime_evlis_observed_head_entry {halt : State → Prop}
    {input : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit headReserve tailReserve ceiling count : Nat}
    {items head tail environment : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeEvlisEntry input before limit (AssemblyConcrete.evlisStackReserve headReserve tailReserve) items environment)
    (itemsCell : AssemblyLisp.fetch input.eval items=some (head,tail)) (nonNil : items≠.atom 0)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ auxiliary remaining, count=5+remaining ∧
      BiosExecutionUntil halt remaining (evlisPrep3 (evlisDispatch auxiliary before)) actual world after events ∧
      EvlisHeadPre input.eval (evlisDispatch auxiliary before) (evlisPrep3 (evlisDispatch auxiliary before)) items head tail ∧
      RuntimeEvalEntry input (evlisPrep3 (evlisDispatch auxiliary before)) limit headReserve head environment ∧
      (evlisDispatch auxiliary before).ip=227 := by
  have nonzero : before.regs .di≠0 := by
    intro zero
    apply nonNil
    apply encodePtr_injective parent.representation.runtime.evaluation.heap.capacity parent.argumentsBound
      (show PtrInHeap input.eval.data.next (.atom 0) from by change (0 : Nat)<32768; decide)
    rw [show (0 : Word)=BitVec.ofNat 16 0 from by decide] at zero
    simpa only [encodePtr] using parent.argumentsWord.symm.trans zero
  obtain ⟨auxiliary,prepCount,dispatchCost,dispatchTail,dispatchCode,frame,dispatchIp⟩ :=
    evlis_nonempty_dispatch_bounded_until parent.code parent.entry nonzero bounded excluded observed
  have transfer := evlis_dispatch_tail_frame parent.representation.runtime.evaluation parent.code auxiliary
  have dispatchRep := runtime_spare_readonly_rep parent.representation transfer.representation frame.memory frame.segments
  have stack : (evlisDispatch auxiliary before).regs .sp=before.regs .sp-BitVec.ofNat 16 0 := by
    simpa using congrFun frame.registers .sp
  have room := runtime_stack_room_child parent.room (offset := 0)
    (childReserve := AssemblyConcrete.evlisStackReserve headReserve tailReserve) (by omega) stack rfl
  have call := runtime_call_pre_control_frame parent.toRuntimeCallPre dispatchRep room dispatchCode frame.segments
    (congrFun frame.registers .bx) frame.direction (congrFun frame.registers .dx)
  have bounds := AssemblyConcrete.evlis_stack_reserve_bounds headReserve tailReserve
  have floor := runtime_stack_room_prefix_floor call.room (used := 4) (by omega)
  obtain ⟨remaining,prepCost,headTrace⟩ := evlis_head_prep_bounded_until dispatchCode dispatchIp call.cs call.ss
    floor.1 call.room.upper (by simpa only [congrFun frame.registers .sp] using bounded) excluded dispatchTail
  have setup := evlis_head_entry dispatchRep.runtime.evaluation itemsCell
    ((congrFun frame.registers .di).trans parent.argumentsWord) call.bx dispatchCode dispatchIp call.cs call.ss
    floor.1 call.room.upper floor.2.2
  have lowerFrame := evlis_prep_runtime_lower_frame dispatchIp dispatchRep.runtime.evaluation.heap.ds call.ss
    floor.1 call.room.upper dispatchRep.spare.bounded floor.2.1
  have headRep := runtime_lower_frame_rep (output := input) dispatchRep setup.2.1.representation rfl rfl lowerFrame
  exact ⟨auxiliary,remaining,by omega,headTrace,setup.2.1,evlis_head_post_runtime_call_entry call headRep setup.2.1,dispatchIp⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_nonempty_dispatch_bounded_until
#print axioms SectorLisp.X86.evlis_head_prep_bounded_until
#print axioms SectorLisp.X86.runtime_evlis_observed_head_entry
