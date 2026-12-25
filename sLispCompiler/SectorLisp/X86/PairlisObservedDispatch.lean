import SectorLisp.X86.PairlisIteration
import SectorLisp.X86.RuntimeCallEntry
import SectorLisp.X86.BiosFullFirstStopExact
import SectorLisp.X86.BiosExecutionUntilInversion

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- Restrict the actual CPU head to its pinned Pairlis instruction bytes.
The actual TEST AF is recovered from the trace rather than assumed. The same
first-stop remainder, endpoint, world and events are retained. -/
theorem pairlis_site_until_cpu_head {halt : State → Prop} {count : Nat} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (site : PairlisSite)
    (entry : before.ip=BitVec.ofNat 16 (pairlisSiteOffset site)) (active : ¬halt before)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ auxiliary remaining, count=remaining+1 ∧
      BiosExecutionUntil halt remaining
        (RuntimeCore.execute auxiliary (pairlisSiteInstruction site) (pairlisSiteLength site) before)
        actual world after events := by
  have decoded := pairlis_site_decoded code site entry
  obtain ⟨remaining,middle,cost,guard,first,tail⟩ :=
    bios_until_cpu_head decoded (bios_until_active_nonempty active observed) observed
  obtain ⟨auxiliary,same⟩ := pairlis_site_cases code site entry (ArchitectureCore.base_step_lift first)
  rw [same] at tail
  exact ⟨auxiliary,remaining,cost,tail⟩

/-- Actual Pairlis TEST344/JZ346 consume two instructions below the caller
ceiling. Defined ZF determines EvCadr404 versus body348; every allowed TEST
AF is covered, and the original trace remainder is preserved. -/
theorem pairlis_bounded_until_dispatch {halt : State → Prop} {ceiling count : Nat}
    {before actual : State} {world after : BiosWorld} {events : List BiosEvent}
    (code : RuntimeCodeLoaded before) (entry : before.ip=344)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ auxiliary remaining, count=2+remaining ∧
      BiosExecutionUntil halt remaining (pairlisDispatch auxiliary before) actual world after events ∧
      RuntimeCodeLoaded (pairlisDispatch auxiliary before) ∧
      PairlisControlFrame before (pairlisDispatch auxiliary before) ∧
      (pairlisDispatch auxiliary before).ip=
        (if (pairlisTest auxiliary before).flags.zero then BitVec.ofNat 16 404 else BitVec.ofNat 16 348) := by
  obtain ⟨auxiliary,testCount,testCost,testTail⟩ := pairlis_site_until_cpu_head code .test entry
    (excluded _ bounded) observed
  change BiosExecutionUntil halt testCount (pairlisTest auxiliary before) actual world after events at testTail
  have testCode : RuntimeCodeLoaded (pairlisTest auxiliary before) := code
  have testSp : (pairlisTest auxiliary before).regs .sp=before.regs .sp := rfl
  obtain ⟨branchAuxiliary,remaining,branchCost,tail⟩ := pairlis_site_until_cpu_head testCode .empty
    (pairlis_test_ip auxiliary entry) (excluded _ (by simpa only [testSp] using bounded)) testTail
  change BiosExecutionUntil halt remaining (pairlisDispatch auxiliary before) actual world after events at tail
  have frame := pairlis_dispatch_frame auxiliary before
  have outCode : RuntimeCodeLoaded (pairlisDispatch auxiliary before) := by
    intro index inside
    simpa only [frame.memory,frame.segments] using code index inside
  exact ⟨auxiliary,remaining,by omega,tail,outCode,frame,pairlis_dispatch_ip auxiliary entry⟩

/-- Readonly actual dispatch retains the complete common entry contract,
including current heap/cache, names and the full spare interval. -/
theorem runtime_pairlis_bounded_until_dispatch {halt : State → Prop}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit reserve ceiling count : Nat}
    {environment : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeCallPre semantic before limit reserve environment) (entry : before.ip=344)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ auxiliary remaining, count=2+remaining ∧
      BiosExecutionUntil halt remaining (pairlisDispatch auxiliary before) actual world after events ∧
      RuntimeCallPre semantic (pairlisDispatch auxiliary before) limit reserve environment := by
  obtain ⟨auxiliary,remaining,cost,tail,code,frame,ip⟩ :=
    pairlis_bounded_until_dispatch parent.code entry bounded excluded observed
  have evaluation := pairlis_control_eval_memory parent.representation.runtime.evaluation frame
  have rep := runtime_spare_readonly_rep parent.representation evaluation frame.memory frame.segments
  have stack : (pairlisDispatch auxiliary before).regs .sp=before.regs .sp-BitVec.ofNat 16 0 := by
    simpa using congrFun frame.registers .sp
  have room := runtime_stack_room_child (output := semantic) (offset := 0) (childReserve := reserve)
    parent.room (by omega) stack rfl
  have common := runtime_call_pre_control_frame parent rep room code frame.segments
    (congrFun frame.registers .bx) frame.direction (congrFun frame.registers .dx)
  exact ⟨auxiliary,remaining,cost,tail,common⟩

/-- Semantic NIL parameters select real EvCadr404 without an assumed branch
result, a fabricated RET or a chosen AF. -/
theorem runtime_pairlis_empty_bounded_until {halt : State → Prop}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit reserve ceiling count : Nat}
    {environment : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeCallPre semantic before limit reserve environment) (entry : before.ip=344)
    (parameterWord : before.regs .di=encodePtr (.atom 0))
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ auxiliary remaining, count=2+remaining ∧
      BiosExecutionUntil halt remaining (pairlisDispatch auxiliary before) actual world after events ∧
      RuntimeCallPre semantic (pairlisDispatch auxiliary before) limit reserve environment ∧
      (pairlisDispatch auxiliary before).ip=404 := by
  obtain ⟨auxiliary,remaining,cost,tail,common⟩ := runtime_pairlis_bounded_until_dispatch
    parent entry bounded excluded observed
  have empty : before.regs .di=0 := by simpa [encodePtr] using parameterWord
  have target : (pairlisDispatch auxiliary before).ip=404 := by
    rw [pairlis_dispatch_ip auxiliary entry,(pairlis_test_zero auxiliary before).mpr empty]
    rfl
  exact ⟨auxiliary,remaining,cost,tail,common,target⟩

/-- A source parameter cell in the represented heap proves its encoded
word nonzero. Actual ZF then selects the first binding body at348 while
preserving the same operational remainder and full entry resources. -/
theorem runtime_pairlis_nonempty_bounded_until {halt : State → Prop}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before actual : State} {limit reserve ceiling count : Nat}
    {parameters p ps environment : Ptr} {world after : BiosWorld} {events : List BiosEvent}
    (parent : RuntimeCallPre semantic before limit reserve environment) (entry : before.ip=344)
    (parameterCell : Lisp.fetch semantic.eval.data.heap parameters=some (p,ps))
    (parameterWord : before.regs .di=encodePtr parameters)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ machine : State, (machine.regs .sp).toNat≤ceiling → ¬halt machine)
    (observed : BiosExecutionUntil halt count before actual world after events) :
    ∃ auxiliary remaining, count=2+remaining ∧
      BiosExecutionUntil halt remaining (pairlisDispatch auxiliary before) actual world after events ∧
      RuntimeCallPre semantic (pairlisDispatch auxiliary before) limit reserve environment ∧
      (pairlisDispatch auxiliary before).ip=348 := by
  obtain ⟨auxiliary,remaining,cost,tail,common⟩ := runtime_pairlis_bounded_until_dispatch
    parent entry bounded excluded observed
  have nonzero := pairlis_parameter_word_nonzero parent.representation.runtime.evaluation.heap parameterCell parameterWord
  exact ⟨auxiliary,remaining,cost,tail,common,pairlis_nonempty_dispatch_ip entry nonzero auxiliary⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.pairlis_site_until_cpu_head
#print axioms SectorLisp.X86.pairlis_bounded_until_dispatch
#print axioms SectorLisp.X86.runtime_pairlis_bounded_until_dispatch
#print axioms SectorLisp.X86.runtime_pairlis_empty_bounded_until
#print axioms SectorLisp.X86.runtime_pairlis_nonempty_bounded_until
