import SectorLisp.X86.AdmittedEvalGcCallerKernelCheck
import SectorLisp.X86.EvalRuntimeGcSpareBios
import SectorLisp.X86.EvalRuntimeGcObservedSpare


namespace SectorLisp.X86.FirmwareAdmittedRuntimeGcFirstCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedCutDraft FirmwareAdmittedTransportDraft
open FirmwareAdmittedEvalGcProcedureDraft

/- SOURCE_ONLY / UNCOMPILED. Construct the actual admitted GC return first
from the qualified original GC caller. Its own copy determines the output.
The original raw finite spare proof is used only to calibrate representation
at that already-constructed actual endpoint by deterministic Core identity.
All original car-first profile/caller/tree/resource conditions remain visible;
there is no Raw-to-SAME inverse, machine endpoint or successful-copy premise. -/
theorem admitted_eval_runtime_application_gc_car_first_full_first_return
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input current : AssemblyConcrete.RuntimeEvalState}
    {before st : State} {limit : Nat} {root environment outputRoot : Ptr} {v : Value}
    {outputHeap : Heap} {outputNext : Nat}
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
    (initial : Compatible st current.eval.world) :
    ∃ count out,
      AdmittedBiosUntil Protected (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
        count st out current.eval.world current.eval.world [] ∧
      EvalProcedurePost input.eval (AssemblyLisp.collect current.eval outputHeap outputNext)
        before out outputRoot ∧ RuntimeSpareRep (AssemblyConcrete.runtimeCollect current outputHeap outputNext) out limit ∧
      Represents outputHeap outputRoot v ∧ count=23+23*(outputNext-input.eval.data.next) ∧
      ArchitectureCore.Steps count st out ∧
      BiosExecution count st out current.eval.world current.eval.world [] ∧ Compatible out current.eval.world := by
  have ordered := rep.spare.ordered
  have nameFloor : current.finish+1≤(st.regs .sp).toNat-4*(v.depth+1) := by omega
  obtain ⟨r,out,steps,actualCopy,trace,post,environmentLive,preservedTree,logical,allActual,
      cost,corePrefix,actualPrefix,actualReturn,compatible,allObserved⟩ :=
    admitted_eval_application_gc_first_sp_return transport pre valid value cs ss es bx forward
      originalLower stack stackUpper capacity fields nameFloor current.eval.world initial
  obtain ⟨fullOut,fullBios,fullPost,fullRep⟩ :=
    eval_runtime_application_gc_spare_bios actualCopy pre rep valid value cs ss es bx forward
      originalLower stack stackUpper capacity fields spareFloor
  have countEqual : 23+23*(r.next-current.eval.data.next)=7+steps := by omega
  rw [countEqual] at fullBios
  have sameFull := ArchitectureCore.core_trace_exact corePrefix.trace (bios_execution_steps fullBios)
  rw [sameFull] at fullRep
  obtain ⟨profileTree,selected,represented,copied,heapResult,nextResult,rootResult⟩ :=
    AssemblyLisp.car_first_heap_collect_result profile
  have treeSame : profileTree=v := represents_unique represented value
  subst profileTree
  have copySame : selected=r := Option.some.inj (copied.symm.trans actualCopy)
  subst r
  rw [←heapResult,←nextResult,←rootResult] at post
  rw [←heapResult,←rootResult] at preservedTree
  rw [←heapResult,←nextResult] at fullRep
  have delta : outputNext-input.eval.data.next=selected.next-current.eval.data.next := by
    rw [nextResult]
    omega
  have costFinal : 7+steps=23+23*(outputNext-input.eval.data.next) := by
    rw [delta]
    omega
  have models := admitted_until_actual_models actualReturn
  exact ⟨7+steps,out,actualReturn,post,fullRep,preservedTree,costFinal,models.2,models.1,compatible⟩

end SectorLisp.X86.FirmwareAdmittedRuntimeGcFirstCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedRuntimeGcFirstCurrentDraft.admitted_eval_runtime_application_gc_car_first_full_first_return


namespace SectorLisp.X86.FirmwareAdmittedRuntimeGcObservedCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY / UNCOMPILED. All original car-first profile, heap/tree, caller,
name, capacity, stack and inclusive-spare conditions are retained. Forward
calibration consumes the SAME actual admitted original-parent first return;
transport preserves Compatibility. No successful copy, expected machine
endpoint/count, Raw-to-SAME inverse or general evaluator closure is assumed. -/
theorem admitted_eval_runtime_application_gc_car_first_observed_spare
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input current : AssemblyConcrete.RuntimeEvalState}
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
    (initial : Compatible st current.eval.world)
    (observed : AdmittedBiosUntil Protected (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
      count st actual current.eval.world after events) :
    EvalProcedurePost input.eval (AssemblyLisp.collect current.eval outputHeap outputNext) before actual outputRoot ∧
      RuntimeSpareRep (AssemblyConcrete.runtimeCollect current outputHeap outputNext) actual limit ∧
      count=23+23*(outputNext-input.eval.data.next) ∧ after=current.eval.world ∧ events=[] ∧
      ArchitectureCore.Steps count st actual ∧
      BiosExecution count st actual current.eval.world current.eval.world [] ∧ Compatible actual after := by
  obtain ⟨post,represented,cost,worldSame,eventsSame,cpu,bios⟩ :=
    eval_runtime_application_gc_car_first_observed_spare profile pre rep valid value
      cs ss es bx forward originalLower stack stackUpper capacity fields spareFloor
      (admitted_until_erases observed)
  exact ⟨post,represented,cost,worldSame,eventsSame,cpu,bios,
    admitted_until_compatible_new transport observed initial⟩

end SectorLisp.X86.FirmwareAdmittedRuntimeGcObservedCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedRuntimeGcObservedCurrentDraft.admitted_eval_runtime_application_gc_car_first_observed_spare

namespace SectorLisp.X86.FirmwareAdmittedRuntimeGcPairCurrentDraft

open ContextualFirmwareDesignDraft FirmwareAdmittedTransportDraft

/- SOURCE_ONLY / UNCOMPILED / NONIMPORT. Full original GC caller/runtime pair
from the genuine First provider and independently calibrated SAME Observed
provider. The pair retains the original car-first semantics, complete caller,
heap/tree/resource/spare conditions and one common initial Compatibility.
No child machine or successful copy hypothesis is supplied. -/
theorem admitted_runtime_gc_car_first_original_goal_pair
    {Compatible : State → BiosWorld → Prop} {Protected : Address → Prop}
    (transport : AdmittedCompatibleTransport Compatible Protected)
    {input current : AssemblyConcrete.RuntimeEvalState}
    {before st : State} {limit : Nat} {root environment outputRoot : Ptr} {v : Value}
    {outputHeap : Heap} {outputNext : Nat}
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
    (initial : Compatible st current.eval.world) :
    (∃ count out,
      AdmittedBiosUntil Protected (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
        count st out current.eval.world current.eval.world [] ∧
      EvalProcedurePost input.eval (AssemblyLisp.collect current.eval outputHeap outputNext)
        before out outputRoot ∧ RuntimeSpareRep (AssemblyConcrete.runtimeCollect current outputHeap outputNext) out limit ∧
      Represents outputHeap outputRoot v ∧ count=23+23*(outputNext-input.eval.data.next) ∧
      ArchitectureCore.Steps count st out ∧
      BiosExecution count st out current.eval.world current.eval.world [] ∧ Compatible out current.eval.world) ∧
    (∀ (count : Nat) (actual : State) (after : BiosWorld) (events : List BiosEvent),
      AdmittedBiosUntil Protected (fun machine => (before.regs .sp).toNat<(machine.regs .sp).toNat)
        count st actual current.eval.world after events →
    EvalProcedurePost input.eval (AssemblyLisp.collect current.eval outputHeap outputNext) before actual outputRoot ∧
      RuntimeSpareRep (AssemblyConcrete.runtimeCollect current outputHeap outputNext) actual limit ∧
      count=23+23*(outputNext-input.eval.data.next) ∧ after=current.eval.world ∧ events=[] ∧
      ArchitectureCore.Steps count st actual ∧
      BiosExecution count st actual current.eval.world current.eval.world [] ∧ Compatible actual after) := by
  constructor
  · exact FirmwareAdmittedRuntimeGcFirstCurrentDraft.admitted_eval_runtime_application_gc_car_first_full_first_return
      transport profile pre rep valid value cs ss es bx forward originalLower stack stackUpper capacity fields spareFloor initial
  · intro count actual after events observed
    exact FirmwareAdmittedRuntimeGcObservedCurrentDraft.admitted_eval_runtime_application_gc_car_first_observed_spare
      transport profile pre rep valid value cs ss es bx forward originalLower stack stackUpper capacity fields spareFloor initial observed

end SectorLisp.X86.FirmwareAdmittedRuntimeGcPairCurrentDraft

#print axioms SectorLisp.X86.FirmwareAdmittedRuntimeGcPairCurrentDraft.admitted_runtime_gc_car_first_original_goal_pair
