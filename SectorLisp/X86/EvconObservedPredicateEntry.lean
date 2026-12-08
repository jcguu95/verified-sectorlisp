import SectorLisp.X86.BiosUntilFullCpuHead
import SectorLisp.X86.EvconUniformRuntimeBios

namespace SectorLisp.X86

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Recover the actual four-instruction predicate prefix from an unrestricted
first-stop run. The two stores and their stack bounds derive the intermediate
active states; the original world, events and endpoint stay in the remainder. -/
theorem evcon_predicate_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {heap : Heap} {next : Nat}
    {world after : BiosWorld} {events : List BiosEvent}
    (rep : MachineHeap before heap next) (code : RuntimeCodeLoaded before)
    (entry : before.ip=390) (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=4+remaining ∧
      BiosExecutionUntil halt remaining (evconPrep4 before) actual world after events := by
  have layout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have firstCode := push_runtime_loaded code layout (.reg .di) 1
  have secondCode : RuntimeCodeLoaded (evconPrep2 before) := firstCode
  have thirdCode : RuntimeCodeLoaded (evconPrep3 before) := secondCode
  have ips : (evconPrep1 before).ip=391 ∧ (evconPrep2 before).ip=393 ∧
      (evconPrep3 before).ip=394 := by
    evcon_prep_simp
    rw [entry]
    decide
  have first : FullCore.step before=some (evconPrep1 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .di)))
      (length := 1) code 390 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (evconPrep1 before)=some (evconPrep2 before) := by
    apply FullCore.runtime_step_window
      (instruction := .core (.mov (.reg .si) (.memory ⟨some .di,none,0,.ds⟩)))
      (length := 2) firstCode 391 2 ips.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have third : FullCore.step (evconPrep2 before)=some (evconPrep3 before) := by
    apply FullCore.runtime_step_window (instruction := .lodsw)
      (length := 1) secondCode 393 1 ips.2.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have fourth : FullCore.step (evconPrep3 before)=some (evconPrep4 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 12)))
      (length := 3) thirdCode 394 3 ips.2.2 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have firstSp : (evconPrep1 before).regs .sp=before.regs .sp-2 := by
    evcon_prep_simp
  have secondSp : (evconPrep2 before).regs .sp=before.regs .sp-2 := by
    evcon_prep_simp
  have thirdSp : (evconPrep3 before).regs .sp=before.regs .sp-2 := by
    evcon_prep_simp
  have decreased : (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 :=
    word_decrement_toNat (before.regs .sp) 2 (by omega)
  obtain ⟨count1,cost1,tail1⟩ := bios_until_full_cpu_head first (excluded before bounded) observed
  obtain ⟨count2,cost2,tail2⟩ := bios_until_full_cpu_head second
    (excluded _ (by rw [firstSp,decreased]; omega)) tail1
  obtain ⟨count3,cost3,tail3⟩ := bios_until_full_cpu_head third
    (excluded _ (by rw [secondSp,decreased]; omega)) tail2
  obtain ⟨remaining,cost4,tail4⟩ := bios_until_full_cpu_head fourth
    (excluded _ (by rw [thirdSp,decreased]; omega)) tail3
  exact ⟨remaining,by omega,tail4⟩

/-- The arbitrary actual Evcon run supplies its own full typed predicate Eval
entry, RAM/spare representation and exact guarded remainder. Shared parent
room supplies all local store floors and the child reserve. No predicate
completion, chosen step count or semantic result is an input. -/
theorem runtime_evcon_observed_predicate_entry {halt : State → Prop}
    {input : AssemblyConcrete.RuntimeEvalState} {before actual : State}
    {limit predicateReserve continuationReserve ceiling count : Nat}
    {clauses clause rest test payload environment : Ptr}
    {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeEvconEntry input before limit
      (AssemblyConcrete.evconStackReserve predicateReserve continuationReserve) clauses environment)
    (clausesCell : AssemblyLisp.fetch input.eval clauses=some (clause,rest))
    (clauseCell : AssemblyLisp.fetch input.eval clause=some (test,payload))
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=4+remaining ∧
      BiosExecutionUntil halt remaining (evconPrep4 before) actual world after events ∧
      EvconPredicatePre input.eval before (evconPrep4 before) clauses test ∧
      RuntimeEvalEntry input (evconPrep4 before) limit predicateReserve test environment := by
  have bounds := AssemblyConcrete.evcon_stack_reserve_bounds predicateReserve continuationReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  obtain ⟨remaining,cost,tail⟩ := evcon_predicate_bounded_until
    parent.representation.runtime.evaluation.heap parent.code parent.entry parent.cs parent.ss
    floor.1 parent.room.upper bounded excluded observed
  have setup := evcon_predicate_runtime_spare_bios parent.representation clausesCell clauseCell
    parent.clausesWord parent.code parent.entry parent.cs parent.ss floor.1 parent.room.upper floor.2.2 floor.2.1
  exact ⟨remaining,cost,tail,setup.2.1,
    evcon_predicate_post_runtime_call_entry parent.toRuntimeCallPre setup.2.2.1 setup.2.1⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.evcon_predicate_bounded_until
#print axioms SectorLisp.X86.runtime_evcon_observed_predicate_entry
