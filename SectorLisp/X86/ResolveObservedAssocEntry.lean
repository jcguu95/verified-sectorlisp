import SectorLisp.X86.BiosUntilFullCpuHead
import SectorLisp.X86.ResolveRuntimeLowerFrame
import SectorLisp.X86.RuntimeCallEntry

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Actual PUSH SI329/CALL330 consume two steps of the original first-stop
trace. The genuine saved-word store protects code; its no-wrap decrement
derives the next active input. The same Assoc374 remainder is retained. -/
theorem resolve_call_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=329)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=2+remaining ∧
      BiosExecutionUntil halt remaining (resolveCall before) actual world after events := by
  have layout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have savedCode := push_runtime_loaded code layout (.reg .si) 1
  have savedIp : (resolveSave before).ip=330 := by
    change before.ip+1=330
    rw [entry]
    rfl
  have savedNat : ((resolveSave before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    change (before.regs .sp-2).toNat=_
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  have save : FullCore.step before=some (resolveSave before) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .si)))
      (length := 1) code 329 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have call : FullCore.step (resolveSave before)=some (resolveCall before) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 41)))
      (length := 3) savedCode 330 3 savedIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  obtain ⟨count1,cost1,tail1⟩ := bios_until_full_cpu_head save (excluded _ bounded) observed
  obtain ⟨remaining,cost2,tail2⟩ := bios_until_full_cpu_head call
    (excluded _ (by rw [savedNat]; omega)) tail1
  exact ⟨remaining,by omega,tail2⟩

/-- An actual resolve329 common entry supplies Assoc374's typed saved-argument
and return333 frame. Shared parent allowance covers the two real stores;
the lower-frame footprint derives full runtime names/spare and zero-reserve
common callee resources. No lookup result or callee completion is assumed. -/
theorem runtime_resolve_observed_assoc_entry {halt : State → Prop}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit reserve ceiling count : Nat}
    {key arguments environment : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeCallPre semantic before limit reserve environment)
    (entry : before.ip=329) (covered : 4≤reserve)
    (keyWord : before.regs .ax=encodePtr key) (keyBound : PtrInHeap semantic.eval.data.next key)
    (argumentWord : before.regs .si=encodePtr arguments)
    (argumentBound : PtrInHeap semantic.eval.data.next arguments)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=2+remaining ∧
      BiosExecutionUntil halt remaining (resolveCall before) actual world after events ∧
      ResolveAssocPre semantic.eval before (resolveCall before) key arguments environment ∧
      RuntimeCallPre semantic (resolveCall before) limit 0 environment := by
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) covered
  obtain ⟨remaining,cost,tail⟩ := resolve_call_bounded_until parent.code entry parent.cs parent.ss
    floor.1 parent.room.upper bounded excluded observed
  have setup := resolve_assoc_entry_execution parent.representation.runtime.evaluation keyWord keyBound
    argumentWord argumentBound parent.environmentWord parent.code entry parent.cs parent.ss
    floor.1 parent.room.upper floor.2.2
  have lowerFrame := resolve_call_runtime_lower_frame entry parent.representation.runtime.evaluation.heap.ds
    parent.ss floor.1 parent.room.upper parent.representation.spare.bounded floor.2.1
  have rep := runtime_lower_frame_rep (output := semantic) parent.representation setup.2.1.representation
    rfl rfl lowerFrame
  have stack : (resolveCall before).regs .sp=before.regs .sp-BitVec.ofNat 16 4 := by
    rw [setup.2.1.stack]
    apply BitVec.eq_of_toNat_eq
    have wordBound := (before.regs .sp).isLt
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,two]
    omega
  have room := runtime_stack_room_child (output := semantic) (offset := 4) (childReserve := 0)
    parent.room (by simpa using covered) stack rfl
  have frame := resolve_call_registers before
  have common := runtime_call_pre_control_frame parent rep room setup.2.1.code setup.2.1.segments
    setup.2.1.bx setup.2.1.direction (frame.2.1 .dx (by decide))
  exact ⟨remaining,cost,tail,setup.2.1,common⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.resolve_call_bounded_until
#print axioms SectorLisp.X86.runtime_resolve_observed_assoc_entry
