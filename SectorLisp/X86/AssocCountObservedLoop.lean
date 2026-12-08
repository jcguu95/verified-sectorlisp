import SectorLisp.X86.AssocObservedIteration
import SectorLisp.X86.AssocUniformBudget

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

private theorem observed_count_assoc_heap_frame {before after : State} {heap : Heap} {next : Nat}
    (represented : MachineHeap before heap next)
    (memory : after.memory = before.memory) (segments : after.segments = before.segments)
    (frontier : after.regs .cx = before.regs .cx) : MachineHeap after heap next := by
  refine ⟨(congrFun segments .ds).trans represented.ds,represented.capacity,
    frontier.trans represented.frontier,represented.domain,represented.children,?_⟩
  intro address car cdr cell
  simpa [MachineCell,loadWord,memory,segments] using represented.encoded address car cdr cell

private theorem observed_count_assoc_code_frame {before after : State} (loaded : RuntimeCodeLoaded before)
    (memory : after.memory = before.memory) (segments : after.segments = before.segments) :
    RuntimeCodeLoaded after := by
  intro i bound
  simpa [memory,segments] using loaded i bound

private theorem observed_count_assoc_branch_register (st : State) (reg : Reg) :
    (assoc4 st).regs reg = (assoc3 st).regs reg := by
  unfold assoc4
  simp only [assocSiteInstruction,FullCore.execute,SectorLisp.X86.execute]
  split <;> rfl

private theorem observed_count_assoc_next_pre {before after : State} {heap : Heap} {next : Nat}
    {key environment tail : Ptr} (pre : AssocPre before heap next key environment)
    (frame : AssocLoopFrame before after) (entry : after.ip = 376)
    (environmentWord : after.regs .si = encodePtr tail) : AssocPre after heap next key tail := by
  refine ⟨observed_count_assoc_heap_frame pre.heapRep frame.memory frame.segments
      (frame.registers .cx (by decide) (by decide)),
    observed_count_assoc_code_frame pre.code frame.memory frame.segments,entry,pre.keyBound,
    (frame.registers .ax (by decide) (by decide)).trans pre.keyWord,environmentWord,
    (frame.registers .bx (by decide) (by decide)).trans pre.bx,?_,
    frame.direction.trans pre.forward,(congrFun frame.segments .cs).trans pre.cs,
    (congrFun frame.segments .ss).trans pre.ss,?_,?_⟩
  · rw [frame.segments]
    exact pre.es
  · rw [frame.registers .sp (by decide) (by decide)]
    exact pre.stackLower
  · rw [frame.registers .sp (by decide) (by decide)]
    exact pre.stackUpper


/-- Logical hit/miss induction determines the count of an arbitrary actual
first return. Each actual iteration is retained; heap words determine SCASW
ZF and the next SI. A hit consumes the actual three-step return suffix.
No matching observed count or recursive machine-success premise is supplied. -/
private theorem observed_count_assoc_loop_cost {heap : Heap} {frontier : Nat}
    {key environment result : Ptr} {misses count : Nat} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (run : AssemblyLisp.AssocCount heap key environment result misses)
    (pre : AssocPre before heap frontier key environment)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after events) :
    count=4*misses+7 ∧ after=world ∧ events=[] := by
  induction run generalizing before count actual world after events with
  | @hit environment binding tail result environmentCell bindingCell =>
    have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
        ¬(before.regs .sp).toNat<(current.regs .sp).toNat := by
      intro current bound
      omega
    obtain ⟨remaining,cost,tailTrace,code,frame,target⟩ :=
      assoc_bounded_until_iteration pre.code pre.entry (Nat.le_refl _) excluded observed
    have comparison := assoc_compare_binding pre.heapRep environmentCell bindingCell
      pre.keyBound pre.keyWord pre.environmentWord pre.bx pre.es pre.forward
    have zero : (assoc3 before).flags.zero=true := comparison.2.2.2.mpr rfl
    have entry : (assoc4 before).ip=383 := by
      rw [assoc_loop_ip pre.entry,zero]
      rfl
    have sp := frame.registers .sp (by decide) (by decide)
    have localTail : BiosExecutionUntil
        (fun current => ((assoc4 before).regs .sp).toNat<(current.regs .sp).toNat)
        remaining (assoc4 before) actual world after events := by
      simpa only [sp] using tailTrace
    have returned := assoc_finish_observed_first_return code entry
      (by simpa only [sp] using pre.stackUpper) localTail
    have remainingCost := returned.1
    exact ⟨by omega,returned.2.2.1,returned.2.2.2⟩
  | @miss environment binding tail other value result misses environmentCell bindingCell different tailRun ih =>
    have excluded : ∀ current : State, (current.regs .sp).toNat≤(before.regs .sp).toNat →
        ¬(before.regs .sp).toNat<(current.regs .sp).toNat := by
      intro current bound
      omega
    obtain ⟨remaining,cost,tailTrace,code,frame,target⟩ :=
      assoc_bounded_until_iteration pre.code pre.entry (Nat.le_refl _) excluded observed
    have comparison := assoc_compare_binding pre.heapRep environmentCell bindingCell
      pre.keyBound pre.keyWord pre.environmentWord pre.bx pre.es pre.forward
    have zero : (assoc3 before).flags.zero=false := by
      cases flag : (assoc3 before).flags.zero with
      | false => rfl
      | true => exact False.elim (different (comparison.2.2.2.mp flag))
    have entry : (assoc4 before).ip=376 := by
      rw [assoc_loop_ip pre.entry,zero]
      rfl
    have environmentWord := (observed_count_assoc_branch_register before .si).trans comparison.2.1
    have nextPre := observed_count_assoc_next_pre pre frame entry environmentWord
    have sp := frame.registers .sp (by decide) (by decide)
    have localTail : BiosExecutionUntil
        (fun current => ((assoc4 before).regs .sp).toNat<(current.regs .sp).toNat)
        remaining (assoc4 before) actual world after events := by
      simpa only [sp] using tailTrace
    have aligned := ih nextPre localTail
    have remainingCost := aligned.1
    exact ⟨by omega,aligned.2.1,aligned.2.2⟩

/-- Actual count is first derived from semantic lookup induction. The old
pinned FullCore refinement then identifies this actual endpoint and supplies
its complete physical heap, original saved return word and readonly caller
frame. World/events and both execution models are those of the original run. -/
theorem assoc_count_loop_observed_refines {heap : Heap} {frontier : Nat}
    {key environment result : Ptr} {misses count : Nat} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (run : AssemblyLisp.AssocCount heap key environment result misses)
    (pre : AssocPre before heap frontier key environment)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after events) :
    count=4*misses+7 ∧ AssocPost before actual heap frontier result ∧ after=world ∧ events=[] ∧
      ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world after events := by
  have aligned := observed_count_assoc_loop_cost run pre observed
  obtain ⟨canonical,reference,post⟩ := assoc_count_loop_refines run pre
  have actualCpu := bios_until_steps observed
  have countedCpu : ArchitectureCore.Steps (4*misses+7) before actual := by
    simpa only [aligned.1] using actualCpu
  have same := ArchitectureCore.full_trace_exact reference countedCpu
  rw [←same] at post
  exact ⟨aligned.1,post,aligned.2.1,aligned.2.2,actualCpu,bios_until_raw observed⟩

/-- An ordinary finite Assoc meaning supplies the miss index; the observed
execution has no budget premise. Its count, full caller/heap post and silent
world follow from the same actual trace. This preserves first-binding lookup. -/
theorem assoc_semantic_loop_observed_refines {heap : Heap} {frontier : Nat}
    {key environment result : Ptr} {count : Nat} {before actual : State}
    {world after : BiosWorld} {events : List BiosEvent}
    (meaning : AssemblyLisp.Assoc heap key environment result)
    (pre : AssocPre before heap frontier key environment)
    (observed : BiosExecutionUntil
      (fun current => (before.regs .sp).toNat<(current.regs .sp).toNat)
      count before actual world after events) :
    ∃ misses, AssemblyLisp.AssocCount heap key environment result misses ∧
      count=4*misses+7 ∧ AssocPost before actual heap frontier result ∧ after=world ∧ events=[] ∧
      ArchitectureCore.Steps count before actual ∧ BiosExecution count before actual world after events := by
  obtain ⟨misses,counted⟩ := AssemblyLisp.assoc_count_of_semantics meaning
  exact ⟨misses,counted,assoc_count_loop_observed_refines counted pre observed⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.assoc_count_loop_observed_refines
#print axioms SectorLisp.X86.assoc_semantic_loop_observed_refines
