import SectorLisp.X86.RuntimeSpareRep
import SectorLisp.X86.EvalGcBios

namespace SectorLisp.X86

open AssemblyConcrete

set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

/-- Actual post-Apply padding and complete GC return the existing Eval
contract together with the complete inclusive spare suffix. The common limit,
not only the current name frontier, lies below all recursive stack writes.
The final table and zero suffix follow from the actual collection footprint. -/
theorem eval_runtime_application_gc_spare_bios {runtimeInput runtimeCurrent : RuntimeEvalState}
    {before st : State} {limit : Nat} {root environment : Ptr} {v : Value} {r : CopyResult}
    (copyRun : copy runtimeCurrent.eval.data.heap runtimeInput.eval.data.next (v.depth+1)
      runtimeCurrent.eval.data.heap runtimeCurrent.eval.data.next root=some r)
    (pre : EvalApplicationGcPre runtimeInput.eval runtimeCurrent.eval before st root environment)
    (runtimeRep : RuntimeSpareRep runtimeCurrent st limit)
    (valid : HeapInvariant runtimeCurrent.eval.data.heap runtimeCurrent.eval.data.next)
    (value : Represents runtimeCurrent.eval.data.heap root v)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (es : before.segments .es=0x7c0) (bx : before.regs .bx=2) (forward : before.flags.direction=false)
    (originalLower : 520≤(before.regs .sp).toNat)
    (stack : 512+4*(v.depth+1)≤(st.regs .sp).toNat) (stackUpper : (st.regs .sp).toNat+5<32768)
    (capacity : runtimeCurrent.eval.data.next+v.cells<8192)
    (fields : ∀ symbol car cdr, runtimeCurrent.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<runtimeCurrent.finish+1 ∧ OldPtr runtimeInput.eval.data.next car ∧ OldPtr runtimeInput.eval.data.next cdr)
    (spareFloor : limit+1≤(st.regs .sp).toNat-4*(v.depth+1)) :
    ∃ out : State,
      let heap := C.compactHeap r.heap runtimeInput.eval.data.next runtimeCurrent.eval.data.next
        (r.next-runtimeCurrent.eval.data.next)
      let next := runtimeInput.eval.data.next+(r.next-runtimeCurrent.eval.data.next)
      let relocated := mapPtr (C.renumber runtimeInput.eval.data.next runtimeCurrent.eval.data.next) r.root
      BiosExecution (23+23*(r.next-runtimeCurrent.eval.data.next)) st out runtimeCurrent.eval.world runtimeCurrent.eval.world [] ∧
      EvalProcedurePost runtimeInput.eval (AssemblyLisp.collect runtimeCurrent.eval heap next) before out relocated ∧
      RuntimeSpareRep (runtimeCollect runtimeCurrent heap next) out limit := by
  have ordered := runtimeRep.spare.ordered
  have floor : runtimeCurrent.finish+1≤(st.regs .sp).toNat-4*(v.depth+1) := by omega
  let input := runtimeInput.eval
  let current := runtimeCurrent.eval
  have frame := eval_gc_padding_frame st
  have padding := eval_gc_padding_execution pre.code pre.ip
  have preparedRep := eval_gc_padding_eval_memory pre.representation
  have preparedCode : RuntimeCodeLoaded (evalGcPadding7 st) := by
    intro i bound
    simpa [frame.memory,frame.segments] using pre.code i bound
  have preparedStack := frame.registers .sp (by decide)
  have preparedMark : loadWord (evalGcPadding7 st) .ss ((evalGcPadding7 st).regs .sp) = encodeCell input.data.next := by
    simpa [loadWord,frame.memory,frame.segments,preparedStack] using pre.savedMark
  have actualCs := (congrFun pre.segments .cs).trans cs
  have actualSs := (congrFun pre.segments .ss).trans ss
  have actualEs := (congrFun pre.segments .es).trans es
  obtain ⟨out,trace,logical,represented,result,resultBound,tree,agree,returned,environment,stackResult,
    outsideFrame,segments,direction,registers,gcBios,allGc⟩ :=
    gc_collection_uniform_execution copyRun preparedRep.heap valid.ordered value pre.heapOrder preparedCode padding.2.1
      ((congrFun frame.segments .cs).trans actualCs) ((congrFun frame.segments .ss).trans actualSs)
      ((congrFun frame.segments .es).trans actualEs) ((frame.registers .bx (by decide)).trans (pre.bx.trans bx))
      (frame.direction.trans (pre.direction.trans forward)) ((frame.registers .ax (by decide)).trans pre.rootWord)
      pre.rootBound preparedMark (by rw [preparedStack]; exact stack)
      (by rw [preparedStack]; exact stackUpper) capacity current.world
  have combined := bios_execution_append
    (bios_execution_base_steps (eval_gc_padding_runtime pre.code pre.ip) current.world) gcBios
  have bios : BiosExecution (23+23*(r.next-current.data.next)) st out current.world current.world [] := by
    simpa only [current,List.nil_append,
      show 7+(16+23*(r.next-runtimeCurrent.eval.data.next))=23+23*(r.next-runtimeCurrent.eval.data.next) from by omega]
      using combined
  obtain ⟨provedOut,steps,post,environmentLive,treeResult,collection,allActual⟩ :=
    eval_application_gc_uniform_procedure copyRun pre valid value cs ss es bx forward originalLower
      stack stackUpper capacity fields floor
  have finalPost := allActual out (bios_execution_steps bios)
  have padded := runtime_gc_padding_spare_rep runtimeRep
  have fullRep := runtime_collection_spare_rep padded finalPost.representation outsideFrame segments
    (by rw [preparedStack]; exact spareFloor)
  exact ⟨out,bios,finalPost,fullRep⟩

/-- The fixed car-first semantic collection selects the same actual root,
heap/frontier and instruction budget, now with carried metadata preserved. -/
theorem eval_runtime_application_gc_car_first_spare_bios {runtimeInput runtimeCurrent : RuntimeEvalState}
    {before st : State} {limit : Nat} {root environment outputRoot : Ptr} {v : Value}
    {outputHeap : Heap} {outputNext : Nat}
    (profile : AssemblyLisp.CarFirstHeapCollect runtimeInput.eval.data.next runtimeCurrent.eval.data.heap
      runtimeCurrent.eval.data.next root outputHeap outputNext outputRoot)
    (pre : EvalApplicationGcPre runtimeInput.eval runtimeCurrent.eval before st root environment)
    (runtimeRep : RuntimeSpareRep runtimeCurrent st limit)
    (valid : HeapInvariant runtimeCurrent.eval.data.heap runtimeCurrent.eval.data.next)
    (value : Represents runtimeCurrent.eval.data.heap root v)
    (cs : before.segments .cs=0x7c0) (ss : before.segments .ss=0x7c0)
    (es : before.segments .es=0x7c0) (bx : before.regs .bx=2) (forward : before.flags.direction=false)
    (originalLower : 520≤(before.regs .sp).toNat)
    (stack : 512+4*(v.depth+1)≤(st.regs .sp).toNat) (stackUpper : (st.regs .sp).toNat+5<32768)
    (capacity : runtimeCurrent.eval.data.next+v.cells<8192)
    (fields : ∀ symbol car cdr, runtimeCurrent.eval.atomicFields symbol=some (car,cdr) →
      symbol+3<runtimeCurrent.finish+1 ∧ OldPtr runtimeInput.eval.data.next car ∧ OldPtr runtimeInput.eval.data.next cdr)
    (spareFloor : limit+1≤(st.regs .sp).toNat-4*(v.depth+1)) :
    ∃ out, BiosExecution (23+23*(outputNext-runtimeInput.eval.data.next)) st out
        runtimeCurrent.eval.world runtimeCurrent.eval.world [] ∧
      EvalProcedurePost runtimeInput.eval (AssemblyLisp.collect runtimeCurrent.eval outputHeap outputNext)
        before out outputRoot ∧ RuntimeSpareRep (runtimeCollect runtimeCurrent outputHeap outputNext) out limit := by
  obtain ⟨tree,r,represented,copied,heapResult,nextResult,rootResult⟩ :=
    AssemblyLisp.car_first_heap_collect_result profile
  have treeSame : tree=v := represents_unique represented value
  subst tree
  obtain ⟨out,bios,post,fullRep⟩ := eval_runtime_application_gc_spare_bios copied pre runtimeRep valid value
    cs ss es bx forward originalLower stack stackUpper capacity fields spareFloor
  have count : outputNext-runtimeInput.eval.data.next=r.next-runtimeCurrent.eval.data.next := by
    rw [nextResult]
    omega
  rw [←heapResult,←nextResult,←rootResult] at post
  rw [←heapResult,←nextResult] at fullRep
  rw [←count] at bios
  exact ⟨out,bios,post,fullRep⟩

end SectorLisp.X86

#print axioms SectorLisp.X86.eval_runtime_application_gc_spare_bios
#print axioms SectorLisp.X86.eval_runtime_application_gc_car_first_spare_bios
