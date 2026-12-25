import SectorLisp.X86.PrintListHeadPrelude
import SectorLisp.X86.PrintListTailObserved

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

private theorem list_head_stack_offsets {before : State} (lower : 4≤(before.regs .sp).toNat) :
    (before.regs .sp-2).toNat=(before.regs .sp).toNat-2 ∧
    (before.regs .sp-2-2).toNat=(before.regs .sp).toNat-4 := by
  have two : (2 : Word)=BitVec.ofNat 16 2 := by decide
  simp only [two]
  have first := word_decrement_toNat (before.regs .sp) 2 (by omega)
  have second := word_decrement_toNat (before.regs .sp-BitVec.ofNat 16 2) 2 (by rw [first]; omega)
  refine ⟨first,?_⟩
  rw [second,first]
  omega

/-- Extract the three real124 PUSH/MOV/CALL instructions from ONE observed
outer trace. Initial heap/code/stack resources derive the post-PUSH CAR read,
saved encoded CDR, return131, code/heap and same actual remaining trace.
No recursive child result or selected successor is a premise. -/
theorem print_list_bounded_until_head_prelude {halt : State → Prop} {ceiling count : Nat}
    {before out : State} {world after : BiosWorld} {events : List BiosEvent}
    {heap : Heap} {next address : Nat} {car cdr : Ptr}
    (heapRep : MachineHeap before heap next) (cell : heap address=some (car,cdr))
    (code : RuntimeCodeLoaded before) (entry : before.ip=124)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (lower : 516≤(before.regs .sp).toNat) (upper : (before.regs .sp).toNat+1<32768)
    (source : before.regs .si=encodeCell address) (bx : before.regs .bx=2)
    (bounded : (before.regs .sp).toNat≤ceiling)
    (excluded : ∀ current : State, (current.regs .sp).toNat≤ceiling → ¬halt current)
    (observed : BiosExecutionUntil halt count before out world after events) :
    ∃ remaining, count=3+remaining ∧
      BiosExecutionUntil halt remaining (printListHeadCall before) out world after events ∧
      RuntimeCodeLoaded (printListHeadCall before) ∧ MachineHeap (printListHeadCall before) heap next ∧
      (printListHeadCall before).ip=167 ∧ (printListHeadCall before).regs .si=encodePtr car ∧
      loadWord (printListHeadCall before) .ss (before.regs .sp-2)=encodePtr cdr ∧
      loadWord (printListHeadCall before) .ss ((printListHeadCall before).regs .sp)=131 ∧
      ArchitectureCore.Steps 3 before (printListHeadCall before) ∧
      BiosExecution 3 before (printListHeadCall before) world world [] := by
  have offsets := list_head_stack_offsets (before := before) (by omega)
  have pushLayout : StackWordLayout before (before.regs .sp-2) :=
    stack_decrement_layout cs ss 2 (by omega) upper
  have pushCode : RuntimeCodeLoaded (printListSaveTail before) :=
    push_runtime_loaded code pushLayout (.memory ⟨some .bx,some .si,0,.ds⟩) 2
  have pushIp : (printListSaveTail before).ip=126 := by
    change before.ip+2=126
    rw [entry]
    rfl
  have loadCode : RuntimeCodeLoaded (printListLoadHead before) := pushCode
  have loadIp : (printListLoadHead before).ip=128 := by
    change (printListSaveTail before).ip+2=128
    rw [pushIp]
    rfl
  obtain ⟨pushAuxiliary,pushCount,pushCost,pushTail⟩ :=
    print_list_until_cpu_head code .saveTail entry (excluded before bounded) observed
  change BiosExecutionUntil halt pushCount (printListSaveTail before) out world after events at pushTail
  have pushSp : (printListSaveTail before).regs .sp=before.regs .sp-2 := rfl
  have pushBound : ((printListSaveTail before).regs .sp).toNat≤ceiling := by
    rw [pushSp,offsets.1]
    omega
  obtain ⟨loadAuxiliary,loadCount,loadCost,loadTail⟩ :=
    print_list_until_cpu_head pushCode .head pushIp (excluded _ pushBound) pushTail
  change BiosExecutionUntil halt loadCount (printListLoadHead before) out world after events at loadTail
  have loadSp : (printListLoadHead before).regs .sp=(printListSaveTail before).regs .sp := rfl
  obtain ⟨callAuxiliary,remaining,callCost,tail⟩ :=
    print_list_until_cpu_head loadCode .callHead loadIp
      (excluded _ (by simpa only [loadSp] using pushBound)) loadTail
  change BiosExecutionUntil halt remaining (printListHeadCall before) out world after events at tail
  have prelude := print_list_head_prelude_execution heapRep cell code entry cs ss lower upper source bx world
  exact ⟨remaining,by omega,tail,prelude.2.2.1,prelude.2.2.2.1,
    prelude.2.2.2.2.1,prelude.2.2.2.2.2.1,prelude.2.2.2.2.2.2.1,
    prelude.2.2.2.2.2.2.2,prelude.1,prelude.2.1⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.print_list_bounded_until_head_prelude
