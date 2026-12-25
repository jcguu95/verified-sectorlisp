import SectorLisp.X86.EvalApplicationObservedDispatch
import SectorLisp.X86.BiosUntilFullCpuHead
import SectorLisp.X86.EvalApplicationRuntimeLowerFrames

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Actual PUSH DX429/PUSH CX430/PUSH AX431/CALL432 consume four steps of
the same first-stop run. Each code-preserving stack store and its no-wrap
decrement derives the next active input; no Evlis endpoint is assumed. -/
theorem eval_application_prep_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=429)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 520≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=4+remaining ∧
      BiosExecutionUntil halt remaining (evalApplicationPrep4 before) actual world after events := by
  have firstLayout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have firstCode := push_runtime_loaded code firstLayout (.reg .dx) 1
  have firstNat : ((evalApplicationPrep1 before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    change (before.regs .sp-2).toNat=_
    exact word_decrement_toNat (before.regs .sp) 2 (by omega)
  have secondLayout : StackWordLayout (evalApplicationPrep1 before)
      ((evalApplicationPrep1 before).regs .sp-2) :=
    stack_decrement_layout (st := evalApplicationPrep1 before) cs ss 2
      (by rw [firstNat]; omega) (by rw [firstNat]; omega)
  have secondCode := push_runtime_loaded firstCode secondLayout (.reg .cx) 1
  have secondNat : ((evalApplicationPrep2 before).regs .sp).toNat=(before.regs .sp).toNat-4 := by
    change (((evalApplicationPrep1 before).regs .sp)-BitVec.ofNat 16 2).toNat=_
    rw [word_decrement_toNat _ 2 (by rw [firstNat]; omega),firstNat]
    omega
  have thirdLayout : StackWordLayout (evalApplicationPrep2 before)
      ((evalApplicationPrep2 before).regs .sp-2) :=
    stack_decrement_layout (st := evalApplicationPrep2 before) cs ss 2
      (by rw [secondNat]; omega) (by rw [secondNat]; omega)
  have thirdCode := push_runtime_loaded secondCode thirdLayout (.reg .ax) 1
  have thirdNat : ((evalApplicationPrep3 before).regs .sp).toNat=(before.regs .sp).toNat-6 := by
    change (((evalApplicationPrep2 before).regs .sp)-BitVec.ofNat 16 2).toNat=_
    rw [word_decrement_toNat _ 2 (by rw [secondNat]; omega),secondNat]
    omega
  have ips : (evalApplicationPrep1 before).ip=430 ∧ (evalApplicationPrep2 before).ip=431 ∧
      (evalApplicationPrep3 before).ip=432 := by
    eval_application_prep_simp
    rw [entry]
    decide
  have first : FullCore.step before=some (evalApplicationPrep1 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .dx)))
      (length := 1) code 429 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (evalApplicationPrep1 before)=some (evalApplicationPrep2 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .cx)))
      (length := 1) firstCode 430 1 ips.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have third : FullCore.step (evalApplicationPrep2 before)=some (evalApplicationPrep3 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .ax)))
      (length := 1) secondCode 431 1 ips.2.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have fourth : FullCore.step (evalApplicationPrep3 before)=some (evalApplicationPrep4 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 65324)))
      (length := 3) thirdCode 432 3 ips.2.2 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  obtain ⟨count1,cost1,tail1⟩ := bios_until_full_cpu_head first (excluded _ bounded) observed
  obtain ⟨count2,cost2,tail2⟩ := bios_until_full_cpu_head second
    (excluded _ (by rw [firstNat]; omega)) tail1
  obtain ⟨count3,cost3,tail3⟩ := bios_until_full_cpu_head third
    (excluded _ (by rw [secondNat]; omega)) tail2
  obtain ⟨remaining,cost4,tail4⟩ := bios_until_full_cpu_head fourth
    (excluded _ (by rw [thirdNat]; omega)) tail3
  exact ⟨remaining,by omega,tail4⟩

/-- Any actual general-application first-stop trace derives the full uniform
Evlis223 entry from its own first fourteen instructions. Shared parent room
justifies all eight stored bytes and the child reserve; actual lower-frame
preservation supplies complete runtime names/spare RAM. The dispatch frame
and actual remainder are retained for later child-return composition. -/
theorem runtime_eval_application_observed_evlis_entry {halt : State → Prop}
    {policy : AssemblyConcrete.StackPolicy} {input current : AssemblyConcrete.RuntimeEvalState}
    {before actual : State} {limit address evlisReserve applyReserve ceiling count : Nat}
    {function arguments environment result : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeEvalEntry input before limit
      (AssemblyConcrete.applicationStackReserve policy current result evlisReserve applyReserve)
      (.cell address) environment)
    (cell : AssemblyLisp.fetch input.eval (.cell address)=some (function,arguments))
    (notQuote : function≠.atom 12) (notCond : function≠.atom 18)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ auxiliary remaining, count=14+remaining ∧
      BiosExecutionUntil halt remaining (evalApplicationPrep4 (evalCondRun auxiliary before))
        actual world after events ∧
      EvalApplicationEntryPost input.eval before (evalCondRun auxiliary before) function arguments ∧
      EvalApplicationEvlisPre input.eval (evalCondRun auxiliary before)
        (evalApplicationPrep4 (evalCondRun auxiliary before)) function arguments environment ∧
      RuntimeEvlisEntry input (evalApplicationPrep4 (evalCondRun auxiliary before))
        limit evlisReserve arguments environment := by
  obtain ⟨auxiliary,prepCount,dispatchCost,dispatchTail,dispatchPost⟩ := eval_application_bounded_until
    parent.representation.runtime.evaluation cell notQuote notCond parent.expressionWord parent.direction
    parent.code parent.entry bounded excluded observed
  have dispatchParent := runtime_application_call_pre_of_dispatch parent dispatchPost
  have bounds := AssemblyConcrete.application_stack_reserve_bounds policy current result evlisReserve applyReserve
  have floor := runtime_stack_room_prefix_floor dispatchParent.room (used := 8) (by omega)
  have dispatchSp := dispatchPost.frame.registers .sp (by decide) (by decide) (by decide)
  obtain ⟨remaining,prepCost,tail⟩ := eval_application_prep_bounded_until dispatchParent.code dispatchPost.entry
    dispatchParent.cs dispatchParent.ss floor.1 dispatchParent.room.upper
    (by simpa only [dispatchSp] using bounded) excluded dispatchTail
  have setup := eval_application_evlis_entry dispatchParent.representation.runtime.evaluation
    dispatchPost.functionWord dispatchPost.argumentWord dispatchParent.environmentWord
    dispatchPost.functionBound dispatchPost.argumentBound dispatchParent.environmentBound
    dispatchParent.code dispatchPost.entry dispatchParent.cs dispatchParent.ss floor.1
    dispatchParent.room.upper floor.2.2
  have frame := eval_application_prep_runtime_lower_frame dispatchPost.entry
    dispatchParent.representation.runtime.evaluation.heap.ds dispatchParent.ss floor.1
    dispatchParent.room.upper dispatchParent.representation.spare.bounded floor.2.1
  have childRep := runtime_lower_frame_rep (output := input) dispatchParent.representation
    setup.2.1.representation rfl rfl frame
  have child := eval_application_evlis_runtime_call_entry dispatchParent childRep setup.2.1
  exact ⟨auxiliary,remaining,by omega,tail,dispatchPost,setup.2.1,child⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_application_prep_bounded_until
#print axioms SectorLisp.X86.runtime_eval_application_observed_evlis_entry
