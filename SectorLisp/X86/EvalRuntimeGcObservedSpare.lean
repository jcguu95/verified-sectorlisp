import SectorLisp.X86.EvalGcProcedureFirstReturn
import SectorLisp.X86.EvalRuntimeGcSpareBios

namespace SectorLisp.X86

set_option maxRecDepth 32768
set_option maxHeartbeats 80000000

/-- The real GC440 first-return theorem supplies its own successful copy and
exact original-Core trace. The full runtime/spare forward result for that
derived copy is aligned by core_trace_exact; arbitrary observed first return
then supplies the same actual endpoint. Full spare representation is thus
proved at the observed state, without a matching count/state or successful
copy premise. All local stack, capacity and old-field conditions are explicit. -/
theorem eval_runtime_application_gc_observed_spare {input current : AssemblyConcrete.RuntimeEvalState}
    {before st actual : State} {limit count : Nat} {root environment : Ptr} {v : Value}
    {after : BiosWorld} {events : List BiosEvent}
    (pre : EvalApplicationGcPre input.eval current.eval before st root environment)
    (rep : RuntimeSpareRep current st limit)
    (valid : HeapInvariant current.eval.data.heap current.eval.data.next)
    (value : Represents current.eval.data.heap root v)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (es : before.segments .es=0x7c0) (bx : before.regs .bx=2) (forward : before.flags.direction=false)
    (originalLower : 520≤(before.regs .sp).toNat)
    (stack : 512+4*(v.depth+1)≤(st.regs .sp).toNat) (stackUpper : (st.regs .sp).toNat+5<32768)
    (capacity : current.eval.data.next+v.cells<8192)
    (fields : ∀ symbol car cdr, current.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<current.finish+1 ∧ OldPtr input.eval.data.next car ∧ OldPtr input.eval.data.next cdr)
    (spareFloor : limit+1≤(st.regs .sp).toNat-4*(v.depth+1))
    (observed : BiosExecutionUntil (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      count st actual current.eval.world after events) :
    ∃ r : CopyResult,
      copy current.eval.data.heap input.eval.data.next (v.depth+1)
        current.eval.data.heap current.eval.data.next root=some r ∧
      let heap := C.compactHeap r.heap input.eval.data.next current.eval.data.next (r.next-current.eval.data.next)
      let next := input.eval.data.next+(r.next-current.eval.data.next)
      let relocated := mapPtr (C.renumber input.eval.data.next current.eval.data.next) r.root
      EvalProcedurePost input.eval (AssemblyLisp.collect current.eval heap next) before actual relocated ∧
      RuntimeSpareRep (AssemblyConcrete.runtimeCollect current heap next) actual limit ∧
      count=23+23*(r.next-current.eval.data.next) ∧ after=current.eval.world ∧ events=[] ∧
      ArchitectureCore.Steps count st actual ∧
      BiosExecution count st actual current.eval.world current.eval.world [] := by
  have ordered := rep.spare.ordered
  have nameFloor : current.finish+1≤(st.regs .sp).toNat-4*(v.depth+1) := by omega
  obtain ⟨r,expected,steps,copied,trace,post,environmentLive,tree,logical,allActual,cost,corePrefix,reference,allObserved⟩ :=
    eval_application_gc_first_sp_return pre valid value cs ss es bx forward originalLower
      stack stackUpper capacity fields nameFloor current.eval.world
  obtain ⟨fullOut,fullBios,fullPost,fullRep⟩ := eval_runtime_application_gc_spare_bios copied pre rep
    valid value cs ss es bx forward originalLower stack stackUpper capacity fields spareFloor
  have countEqual : 23+23*(r.next-current.eval.data.next)=7+steps := by omega
  rw [countEqual] at fullBios
  have sameFull := ArchitectureCore.core_trace_exact corePrefix.trace (bios_execution_steps fullBios)
  rw [sameFull] at fullRep
  obtain ⟨countSame,stateSame,worldSame,eventsSame,actualPost⟩ :=
    allObserved count actual after events observed
  have actualRep : RuntimeSpareRep
      (AssemblyConcrete.runtimeCollect current
        (C.compactHeap r.heap input.eval.data.next current.eval.data.next (r.next-current.eval.data.next))
        (input.eval.data.next+(r.next-current.eval.data.next))) actual limit := by
    rw [stateSame]
    exact fullRep
  have raw := bios_until_raw observed
  rw [worldSame,eventsSame] at raw
  exact ⟨r,copied,actualPost,actualRep,countSame.trans countEqual.symm,worldSame,eventsSame,
    bios_until_steps observed,raw⟩

/-- A fixed car-first semantic collection selects the same copy as the
observed GC result. Its heap, next frontier and relocated root are obtained by
functional-copy identity. Arbitrary actual count/world/events remain inputs;
full original caller post, names/spare and exact silent cost are conclusions. -/
theorem eval_runtime_application_gc_car_first_observed_spare {input current : AssemblyConcrete.RuntimeEvalState}
    {before st actual : State} {limit count outputNext : Nat} {root environment outputRoot : Ptr}
    {outputHeap : Heap} {v : Value} {after : BiosWorld} {events : List BiosEvent}
    (profile : AssemblyLisp.CarFirstHeapCollect input.eval.data.next current.eval.data.heap
      current.eval.data.next root outputHeap outputNext outputRoot)
    (pre : EvalApplicationGcPre input.eval current.eval before st root environment)
    (rep : RuntimeSpareRep current st limit)
    (valid : HeapInvariant current.eval.data.heap current.eval.data.next)
    (value : Represents current.eval.data.heap root v)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (es : before.segments .es=0x7c0) (bx : before.regs .bx=2) (forward : before.flags.direction=false)
    (originalLower : 520≤(before.regs .sp).toNat)
    (stack : 512+4*(v.depth+1)≤(st.regs .sp).toNat) (stackUpper : (st.regs .sp).toNat+5<32768)
    (capacity : current.eval.data.next+v.cells<8192)
    (fields : ∀ symbol car cdr, current.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<current.finish+1 ∧ OldPtr input.eval.data.next car ∧ OldPtr input.eval.data.next cdr)
    (spareFloor : limit+1≤(st.regs .sp).toNat-4*(v.depth+1))
    (observed : BiosExecutionUntil (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      count st actual current.eval.world after events) :
    EvalProcedurePost input.eval (AssemblyLisp.collect current.eval outputHeap outputNext) before actual outputRoot ∧
      RuntimeSpareRep (AssemblyConcrete.runtimeCollect current outputHeap outputNext) actual limit ∧
      count=23+23*(outputNext-input.eval.data.next) ∧ after=current.eval.world ∧ events=[] ∧
      ArchitectureCore.Steps count st actual ∧
      BiosExecution count st actual current.eval.world current.eval.world [] := by
  obtain ⟨tree,selected,represented,copied,heapResult,nextResult,rootResult⟩ :=
    AssemblyLisp.car_first_heap_collect_result profile
  have treeSame : tree=v := represents_unique represented value
  subst tree
  obtain ⟨r,actualCopy,post,fullRep,cost,worldSame,eventsSame,cpu,bios⟩ :=
    eval_runtime_application_gc_observed_spare pre rep valid value cs ss es bx forward originalLower
      stack stackUpper capacity fields spareFloor observed
  have same : selected=r := Option.some.inj (copied.symm.trans actualCopy)
  subst r
  rw [←heapResult,←nextResult,←rootResult] at post
  rw [←heapResult,←nextResult] at fullRep
  have countEqual : outputNext-input.eval.data.next=selected.next-current.eval.data.next := by
    rw [nextResult]
    omega
  rw [←countEqual] at cost
  exact ⟨post,fullRep,cost,worldSame,eventsSame,cpu,bios⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_runtime_application_gc_observed_spare
#print axioms SectorLisp.X86.eval_runtime_application_gc_car_first_observed_spare
