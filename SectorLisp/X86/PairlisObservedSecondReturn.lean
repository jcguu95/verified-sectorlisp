import SectorLisp.X86.PairlisObservedFirstReturn

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Real XCHG358/XCHG359/CALL360 consume three instructions of the same
arbitrary first-stop trace. Both exchanges keep SP; CALL stores363 below it.
The fetched code after that store follows from the actual stack layout. -/
theorem pairlis_second_prep_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {heap : Heap} {next : Nat} {world after : BiosWorld} {events : List BiosEvent}
    (rep : MachineHeap before heap next) (code : RuntimeCodeLoaded before) (entry : before.ip=358)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (pairlisSecond3 before) actual world after events ∧
      RuntimeCodeLoaded (pairlisSecond3 before) ∧ (pairlisSecond3 before).ip=240 := by
  have firstCode : RuntimeCodeLoaded (pairlisSecond1 before) := code
  have secondCode : RuntimeCodeLoaded (pairlisSecond2 before) := firstCode
  have firstIp : (pairlisSecond1 before).ip=359 := by pairlis_second_simp; rw [entry]; rfl
  have secondIp : (pairlisSecond2 before).ip=360 := by pairlis_second_simp; rw [entry]; rfl
  have firstSp : (pairlisSecond1 before).regs .sp=before.regs .sp := by pairlis_second_simp
  have secondSp : (pairlisSecond2 before).regs .sp=before.regs .sp := by pairlis_second_simp
  have firstStep : FullCore.step before=some (pairlisSecond1 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.xchgReg .ax .di)) (length := 1)
      code 358 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have secondStep : FullCore.step (pairlisSecond1 before)=some (pairlisSecond2 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.xchgReg .ax .dx)) (length := 1)
      firstCode 359 1 firstIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have thirdStep : FullCore.step (pairlisSecond2 before)=some (pairlisSecond3 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 65413))) (length := 3)
      secondCode 360 3 secondIp (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  obtain ⟨count1,cost1,tail1⟩ := bios_full_until_cpu_head firstStep (excluded _ bounded) observed
  obtain ⟨count2,cost2,tail2⟩ := bios_full_until_cpu_head secondStep
    (excluded _ (by simpa only [firstSp] using bounded)) tail1
  obtain ⟨remaining,cost3,tail⟩ := bios_full_until_cpu_head thirdStep
    (excluded _ (by simpa only [secondSp] using bounded)) tail2
  have prepared := pairlis_second_execution rep code entry cs ss lower upper
  exact ⟨remaining,by omega,tail,prepared.2.2.2.1,prepared.2.2.2.2.1⟩

/-- The second real Cons is cut at its own lower SP and proved to return in
six instructions. The actual allocation of (binding . environment), real363
return, saved caller words and full names/spare representation then follow.
The original outer trace continues after nine instructions; no successful
Cons count, endpoint or output representation is supplied as an input. -/
theorem runtime_pairlis_observed_second_return {halt : State → Prop}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit reserve ceiling count : Nat}
    {binding environment : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeCallPre semantic before limit reserve environment) (entry : before.ip=358)
    (covered : 2≤reserve)
    (bindingWord : before.regs .ax=encodePtr binding) (bindingBound : PtrInHeap semantic.eval.data.next binding)
    (capacity : semantic.eval.data.next+1<8192)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=9+remaining ∧
      BiosExecutionUntil halt remaining (pairlisSecond before) actual world after events ∧
      PairlisSecondPost semantic.eval before (pairlisSecond before) binding environment ∧
      RuntimeSpareRep (runtimeAlloc semantic binding environment) (pairlisSecond before) limit := by
  have floor := runtime_stack_room_prefix_floor parent.room (used := 2) covered
  obtain ⟨consSuffixCount,prepCost,consSuffix,calledCode,calledIp⟩ := pairlis_second_prep_bounded_until
    parent.representation.runtime.evaluation.heap parent.code entry parent.cs parent.ss floor.1
    parent.room.upper bounded excluded observed
  have layout := pairlis_second_cons_layout parent.representation.runtime.evaluation parent.code entry capacity
    parent.bx parent.cs parent.ss floor.1 parent.room.upper
  have frame := pairlis_second_registers before
  have calledNat : ((pairlisSecond3 before).regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [frame.2.2.2.2.2.1]
    exact word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have calledUpper : ((pairlisSecond3 before).regs .sp).toNat+1<32768 := by
    rw [calledNat]
    have upper := parent.room.upper
    omega
  have endpoint : ((pairlisSecond3 before).regs .sp).toNat<(actual.regs .sp).toNat := by
    have stopped := bios_until_stopped observed
    by_cases above : ((pairlisSecond3 before).regs .sp).toNat<(actual.regs .sp).toNat
    · exact above
    · have below : (actual.regs .sp).toNat≤ceiling := by rw [calledNat] at above; omega
      exact False.elim ((excluded actual below) stopped)
  obtain ⟨consCount,remaining,returned,next,prefixEvents,tailEvents,cutCost,eventOrder,first,guarded,last⟩ :=
    bios_until_first_cut (cut := fun machine => ((pairlisSecond3 before).regs .sp).toNat<(machine.regs .sp).toNat)
      consSuffix endpoint
  obtain ⟨consCost,stateSame,worldSame,eventsSame,consCpu,consBios⟩ :=
    cons_observed_first_return calledCode calledIp (cons_space_of_layout layout) calledUpper first
  rw [stateSame,worldSame] at last
  rw [eventsSame,List.nil_append] at eventOrder
  rw [←eventOrder] at last
  change BiosExecutionUntil halt remaining (pairlisSecond before) actual world after events at last
  have reference := pairlis_second_cons_execution parent.representation.runtime.evaluation bindingWord
    parent.environmentWord bindingBound parent.environmentBound parent.code entry capacity parent.bx parent.cs parent.ss
    floor.1 parent.room.upper floor.2.2
  have post := reference.2.2.1
  have lowerFrame := pairlis_second_lower_frame parent.representation.runtime.evaluation parent.code entry capacity
    parent.bx parent.cs parent.ss floor.1 parent.room.upper parent.representation.spare.bounded floor.2.1
  have rep := runtime_lower_frame_rep (output := runtimeAlloc semantic binding environment) parent.representation
    post.representation rfl rfl lowerFrame
  exact ⟨remaining,by omega,last,post,rep⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_second_prep_bounded_until
#print axioms SectorLisp.X86.runtime_pairlis_observed_second_return
