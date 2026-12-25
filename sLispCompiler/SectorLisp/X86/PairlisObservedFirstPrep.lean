import SectorLisp.X86.PairlisObservedDispatch
import SectorLisp.X86.PairlisLowerFrames

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Consume the actual five-instruction first binding prelude. Real stack
layouts derive code preservation after PUSH and CALL. Every instruction input
stays below the caller ceiling, retaining the same arbitrary first-stop
endpoint, remainder, world and events; no five-step success is assumed. -/
theorem pairlis_prep_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {heap : Heap} {next : Nat} {world after : BiosWorld} {events : List BiosEvent}
    (rep : MachineHeap before heap next) (code : RuntimeCodeLoaded before) (entry : before.ip=348)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=5+remaining ∧
      BiosExecutionUntil halt remaining (pairlisPrep5 before) actual world after events ∧
      RuntimeCodeLoaded (pairlisPrep5 before) ∧ (pairlisPrep5 before).ip=240 := by
  have firstCode : RuntimeCodeLoaded (pairlisPrep1 before) := code
  have firstSp : (pairlisPrep1 before).regs .sp=before.regs .sp := by pairlis_prep_simp
  have pushLayout : StackWordLayout (pairlisPrep1 before) ((pairlisPrep1 before).regs .sp-2) :=
    stack_decrement_layout (st := pairlisPrep1 before) cs ss 2
      (by rw [firstSp]; omega) (by rw [firstSp]; exact upper)
  have secondCode := push_runtime_loaded firstCode pushLayout (.memory ⟨some .bx,some .di,0,.ds⟩) 2
  have thirdCode : RuntimeCodeLoaded (pairlisPrep3 before) := secondCode
  have fourthCode : RuntimeCodeLoaded (pairlisPrep4 before) := thirdCode
  have firstIp : (pairlisPrep1 before).ip=349 := by pairlis_prep_simp; rw [entry]; rfl
  have secondIp : (pairlisPrep2 before).ip=351 := by pairlis_prep_simp; rw [entry]; rfl
  have thirdIp : (pairlisPrep3 before).ip=353 := by pairlis_prep_simp; rw [entry]; rfl
  have fourthIp : (pairlisPrep4 before).ip=355 := by pairlis_prep_simp; rw [entry]; rfl
  have secondSp : (pairlisPrep2 before).regs .sp=before.regs .sp-2 := by pairlis_prep_simp
  have thirdSp : (pairlisPrep3 before).regs .sp=before.regs .sp-2 := by pairlis_prep_simp
  have fourthSp := (pairlis_prep_register_frame before).1
  have decremented : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  have firstStep : FullCore.step before=some (pairlisPrep1 before) := by
    apply FullCore.runtime_step_window (instruction := .lodsw) (length := 1) code 348 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have secondStep : FullCore.step (pairlisPrep1 before)=some (pairlisPrep2 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.memory ⟨some .bx,some .di,0,.ds⟩)))
      (length := 2) firstCode 349 2 firstIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have thirdStep : FullCore.step (pairlisPrep2 before)=some (pairlisPrep3 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.mov (.reg .di) (.memory ⟨some .di,none,0,.ds⟩)))
      (length := 2) secondCode 351 2 secondIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have fourthStep : FullCore.step (pairlisPrep3 before)=some (pairlisPrep4 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.mov (.reg .si) (.memory ⟨some .si,none,0,.ds⟩)))
      (length := 2) thirdCode 353 2 thirdIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have fifthStep : FullCore.step (pairlisPrep4 before)=some (pairlisPrep5 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 65418)))
      (length := 3) fourthCode 355 3 fourthIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  obtain ⟨count1,cost1,tail1⟩ := bios_full_until_cpu_head firstStep (excluded _ bounded) observed
  obtain ⟨count2,cost2,tail2⟩ := bios_full_until_cpu_head secondStep
    (excluded _ (by simpa only [firstSp] using bounded)) tail1
  obtain ⟨count3,cost3,tail3⟩ := bios_full_until_cpu_head thirdStep
    (excluded _ (by rw [secondSp,decremented]; omega)) tail2
  obtain ⟨count4,cost4,tail4⟩ := bios_full_until_cpu_head fourthStep
    (excluded _ (by rw [thirdSp,decremented]; omega)) tail3
  obtain ⟨remaining,cost5,tail⟩ := bios_full_until_cpu_head fifthStep
    (excluded _ (by rw [fourthSp,decremented]; omega)) tail4
  have prepared := pairlis_prep_execution rep code entry cs ss lower upper
  exact ⟨remaining,by omega,tail,prepared.2.2.1,prepared.2.2.2⟩

/-- The actual prelude derives the first Cons convention: AX argument car,
DI parameter car, SI argument tail, saved parameter tail and real return358.
The original four-byte allowance protects heap, names and full spare RAM;
the child common entry and Cons layout are reconstructed from those actual
stores and current capacity, not assumed as machine postconditions. -/
theorem runtime_pairlis_observed_first_cons_entry {halt : State → Prop}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit reserve ceiling count : Nat}
    {parameters arguments p ps q qs environment : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeCallPre semantic before limit reserve environment) (entry : before.ip=348)
    (covered : 4≤reserve)
    (parameterCell : Lisp.fetch semantic.eval.data.heap parameters=some (p,ps))
    (argumentCell : Lisp.fetch semantic.eval.data.heap arguments=some (q,qs))
    (parameterWord : before.regs .di=encodePtr parameters) (argumentWord : before.regs .si=encodePtr arguments)
    (capacity : semantic.eval.data.next+1<8192)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=5+remaining ∧
      BiosExecutionUntil halt remaining (pairlisPrep5 before) actual world after events ∧
      RuntimeCallPre semantic (pairlisPrep5 before) limit 0 environment ∧
      ConsLayout (pairlisPrep5 before) ∧ (pairlisPrep5 before).ip=240 ∧
      (pairlisPrep5 before).regs .ax=encodePtr q ∧ (pairlisPrep5 before).regs .di=encodePtr p ∧
      (pairlisPrep5 before).regs .si=encodePtr qs ∧
      loadWord (pairlisPrep5 before) .ss (before.regs .sp-2)=encodePtr ps ∧
      loadWord (pairlisPrep5 before) .ss ((pairlisPrep5 before).regs .sp)=358 := by
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) covered
  obtain ⟨remaining,cost,tail,code,ip⟩ := pairlis_prep_bounded_until parent.representation.runtime.evaluation.heap
    parent.code entry parent.cs parent.ss floor.1 parent.room.upper bounded excluded observed
  have evaluation := pairlis_prep_eval_memory parent.representation.runtime.evaluation parent.code entry
    parent.cs parent.ss floor.1 parent.room.upper floor.2.2
  have lowerFrame := pairlis_prep_lower_frame parent.representation.runtime.evaluation.heap.ds entry
    parent.ss floor.1 parent.room.upper parent.representation.spare.bounded floor.2.1
  have rep := runtime_lower_frame_rep (output := semantic) parent.representation evaluation rfl rfl lowerFrame
  have frame := pairlis_prep_register_frame before
  have stack : (pairlisPrep5 before).regs .sp=before.regs .sp-BitVec.ofNat 16 4 := by
    rw [frame.2.1]
    apply BitVec.eq_of_toNat_eq
    have bound := (before.regs .sp).isLt
    have two : (2 : Word).toNat=2 := by decide
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,two]
    omega
  have room := runtime_stack_room_child (output := semantic) (offset := 4) (childReserve := 0)
    parent.room (by simpa using covered) stack rfl
  have common := runtime_call_pre_control_frame parent rep room code frame.2.2.2.2.2.2.1
    frame.2.2.2.2.1 (congrArg (fun flags => flags.direction) frame.2.2.2.2.2.2.2) frame.2.2.2.1
  have layout := pairlis_first_cons_layout parent.representation.runtime.evaluation parent.code entry capacity
    parent.bx parent.cs parent.ss floor.1 parent.room.upper
  have words := pairlis_first_cons_arguments parent.representation.runtime.evaluation.heap parameterCell argumentCell
    parameterWord argumentWord parent.direction parent.cs parent.ss floor.1 parent.room.upper
  have saved := pairlis_prep_saved_parameter_tail parent.representation.runtime.evaluation.heap parameterCell
    parameterWord parent.bx entry parent.ss floor.1 parent.room.upper
  exact ⟨remaining,cost,tail,common,layout,ip,words.1,words.2.1,words.2.2,saved,pairlis_first_cons_return entry⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_prep_bounded_until
#print axioms SectorLisp.X86.runtime_pairlis_observed_first_cons_entry
