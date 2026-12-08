import SectorLisp.X86.EvlisObservedHeadReturn

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Recover actual POP234/PUSH235/CALL236, keeping the original first-stop
remainder and BIOS observations. POP reads the saved tail before either store;
its nonwrapping SP increment stays below the outer caller ceiling. -/
theorem evlis_tail_prep_bounded_until {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=234)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 514≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+3<32768)
    (bounded : (before.regs .sp).toNat+2≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (evlisTailPrep3 before) actual world after events := by
  have firstCode : RuntimeCodeLoaded (evlisTailPrep1 before) := code
  have firstSp : (evlisTailPrep1 before).regs .sp=before.regs .sp+2 := by evlis_tail_prep_simp
  have pushOffset : (evlisTailPrep1 before).regs .sp-2=before.regs .sp := by evlis_tail_prep_simp
  have layout : StackWordLayout (evlisTailPrep1 before) ((evlisTailPrep1 before).regs .sp-2) := by
    refine ⟨cs,ss,?_,?_⟩
    · rw [pushOffset]
      omega
    · rw [pushOffset]
      omega
  have secondCode := push_runtime_loaded firstCode layout (.reg .ax) 1
  have ips : (evlisTailPrep1 before).ip=235 ∧ (evlisTailPrep2 before).ip=236 := by
    evlis_tail_prep_simp
    rw [entry]
    decide
  have first : FullCore.step before=some (evlisTailPrep1 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.pop .di))
      (length := 1) code 234 1 entry (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have second : FullCore.step (evlisTailPrep1 before)=some (evlisTailPrep2 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.push (.reg .ax)))
      (length := 1) firstCode 235 1 ips.1 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have third : FullCore.step (evlisTailPrep2 before)=some (evlisTailPrep3 before) := by
    apply FullCore.runtime_step_window (instruction := .core (.callRelative (BitVec.ofNat 16 65520)))
      (length := 3) secondCode 236 3 ips.2 (by decide) (by decide)
    intro suffix
    cases suffix <;> rfl
  have firstNat : ((evlisTailPrep1 before).regs .sp).toNat=(before.regs .sp).toNat+2 := by
    rw [firstSp]
    simp only [BitVec.toNat_add,show (2 : Word).toNat=2 from by decide]
    have capacity := (before.regs .sp).isLt
    omega
  have secondSp : (evlisTailPrep2 before).regs .sp=before.regs .sp := by evlis_tail_prep_simp
  obtain ⟨count1,cost1,tail1⟩ := bios_until_full_cpu_head first (excluded _ (by omega)) observed
  obtain ⟨count2,cost2,tail2⟩ := bios_until_full_cpu_head second
    (excluded _ (by rw [firstNat]; exact bounded)) tail1
  obtain ⟨remaining,cost3,tail3⟩ := bios_until_full_cpu_head third
    (excluded _ (by rw [secondSp]; omega)) tail2
  exact ⟨remaining,by omega,tail3⟩

/-- After the proved actual head return, the original saved tail and head
result supply the actual recursive Evlis223 entry. Concrete head semantics
preserves atomic maps; original room derives every store floor and the child
reserve. Full post-head heap/cache/names/world/spare are carried through the
real prefix, with the same original guarded remainder. The head post is the
previous actual first-cut result, not a premise of a final common goal. -/
theorem runtime_evlis_observed_tail_entry {halt : State → Prop}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle : AssemblyConcrete.RuntimeEvalState} {before returned actual : State}
    {limit headReserve tailReserve ceiling count : Nat} {head tail environment value : Ptr}
    {headEvents events : List BiosEvent} {world after : BiosWorld}
    (parent : RuntimeCallPre input before limit (AssemblyConcrete.evlisStackReserve headReserve tailReserve) environment)
    (headRun : AssemblyConcrete.Eval readerContext printContext input head environment middle value headEvents)
    (post : EvlisHeadReturnPost input.eval middle.eval before returned tail value)
    (rep : RuntimeSpareRep middle returned limit)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count returned actual world after events) :
    ∃ remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (evlisTailPrep3 returned) actual world after events ∧
      EvlisTailPre middle.eval returned (evlisTailPrep3 returned) tail value ∧
      RuntimeEvlisEntry middle (evlisTailPrep3 returned) limit tailReserve tail environment := by
  have bounds := AssemblyConcrete.evlis_stack_reserve_bounds headReserve tailReserve
  have floor := runtime_stack_room_prefix_floor parent.room (used := 4) (by omega)
  have returnedNat : (returned.regs .sp).toNat=(before.regs .sp).toNat-2 := by
    rw [post.stack]
    exact word_decrement_toNat (before.regs .sp) 2 (by have lower := floor.1; omega)
  have returnedLower : 514≤(returned.regs .sp).toNat := by rw [returnedNat]; have lower := floor.1; omega
  have returnedUpper : (returned.regs .sp).toNat+3<32768 := by
    rw [returnedNat]
    have upper := parent.room.upper
    have lower := floor.1
    omega
  have returnedBounded : (returned.regs .sp).toNat+2≤ceiling := by
    rw [returnedNat]
    have lower := floor.1
    omega
  have returnedFloor : limit<(returned.regs .sp).toNat-2 := by
    rw [returnedNat]
    have below := floor.2.1
    omega
  have returnedAtomic : ∀ symbol car cdr, middle.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<(returned.regs .sp).toNat-2 := by
    intro symbol car cdr defined
    rw [AssemblyConcrete.eval_atomic_fields headRun] at defined
    have below := floor.2.2 symbol car cdr defined
    rw [returnedNat]
    omega
  have returnedCs := (congrFun post.segments .cs).trans parent.cs
  have returnedSs := (congrFun post.segments .ss).trans parent.ss
  obtain ⟨remaining,cost,tailTrace⟩ := evlis_tail_prep_bounded_until post.code post.entry returnedCs returnedSs
    returnedLower returnedUpper returnedBounded excluded observed
  have setup := evlis_tail_entry rep.runtime.evaluation post.savedTail post.resultWord post.tailBound post.resultBound
    post.code post.entry returnedCs returnedSs returnedLower returnedUpper returnedAtomic
  have lowerFrame := evlis_tail_prep_runtime_lower_frame post.entry rep.runtime.evaluation.heap.ds returnedSs
    returnedLower returnedUpper rep.spare.bounded returnedFloor
  have tailRep := runtime_lower_frame_rep (output := middle) rep setup.2.1.representation rfl rfl lowerFrame
  exact ⟨remaining,cost,tailTrace,setup.2.1,evlis_tail_runtime_call_entry parent headRun tailRep post setup.2.1⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.evlis_tail_prep_bounded_until
#print axioms SectorLisp.X86.runtime_evlis_observed_tail_entry
