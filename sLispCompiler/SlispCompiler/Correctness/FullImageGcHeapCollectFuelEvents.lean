import SlispCompiler.Correctness.FullImageGcHeapCollectEvents
import SlispCompiler.Correctness.FullImageGcCallerFuelValueEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Representation and finite resource bounds construct the exact canonical
source copy and the entire event execution. The semantic car-first profile
is derived from that copy, never from a separate successful machine trace. -/
theorem fullCompile_gc_heap_collect_fuel_event_refinement
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text = .ok image)
    {h : Heap} {mark base : Nat} {root : Ptr} {value : Value} {before : InputControl.State Memory}
    (pre : FullImageGcCallerPre image before.bus.machine.arch h mark base root (value.depth+1))
    (valid : HeapInvariant h base) (represents : Represents h root value)
    (heapBudget : base+value.cells+1 < 8192) (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ outHeap outNext outRoot final steps events,
      FullImageGcHeapCollectEventPost image environment profiles haltProfile waitProfile before final
        h outHeap mark base outNext steps root outRoot value events ∧
      (∀ p : Address, SectorLisp.X86.CollectionOutside before.bus.machine.arch mark (base+value.cells) (value.depth+1) p →
        final.bus.machine.arch.memory p = before.bus.machine.arch.memory p) := by
  obtain ⟨result,final,steps,events,copyRun,run,core,machineHeap,invariant,tree,ax,ip,dx,sp,
    runtime,code,data,world,inputs,queue,cursor,quietFinal,continuation,fuelFrame,upper⟩ :=
    fullCompile_gc_caller_fuel_value_event_refinement profiles haltProfile waitProfile compiled pre valid represents
      (Nat.lt_succ_self _) heapBudget platform quiet
  have profile := AssemblyLisp.CarFirstHeapCollect.run represents copyRun
  have frame := SectorLisp.X86.copy_source_prefix_frame copyRun
    (C.regionClosed_initial (heapOrdered_oldClosed valid.ordered mark)) pre.staged.order (Nat.le_refl _)
  have agree : OldAgree h (C.compactHeap result.heap mark base (result.next-base)) mark := by
    intro a old
    rw [C.compactHeap_old result.heap mark base (result.next-base) a old]
    exact frame a (by have := pre.staged.order; omega)
  have collectionFrame : ∀ p : Address,
      SectorLisp.X86.CollectionOutside before.bus.machine.arch mark (base+value.cells) (value.depth+1) p →
      final.bus.machine.arch.memory p = before.bus.machine.arch.memory p := by
    intro p outside
    apply fuelFrame p
    unfold SectorLisp.X86.CollectionOutside at outside ⊢
    rcases outside with low | middle | high
    · exact Or.inl low
    · exact Or.inr (Or.inl middle)
    · exact Or.inr (Or.inr (by omega))
  exact ⟨_,_,_,final,steps,events,⟨run,core,profile,AssemblyLisp.car_first_heap_collect_erases profile,
    machineHeap,invariant,tree,agree,ax,ip,dx,sp,runtime,code,data,quietFinal,continuation⟩,collectionFrame⟩

end SlispCompiler.Correctness
