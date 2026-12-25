import SlispCompiler.Correctness.FullImageGcCallerValueEvents
import SectorLisp.AssemblyCarFirstGc

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The enclosing collector's SAME event endpoint realizes the evaluator's
exact car-first heap, frontier and pointer identity, with its value, old
prefix and machine continuation resources. -/
structure FullImageGcHeapCollectEventPost (image : Image)
    (environment : InterruptLifecycle.Environment Memory) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (before final : InputControl.State Memory) (h outHeap : Heap) (mark base outNext steps : Nat)
    (root outRoot : Ptr) (value : Value) (events : List RunControl.Event) : Prop where
  execution : RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final)
  trace : SectorLisp.X86.ArchitectureCore.Steps (4+steps+8) before.bus.machine.arch final.bus.machine.arch
  profile : AssemblyLisp.CarFirstHeapCollect mark h base root outHeap outNext outRoot
  collect : C.HeapCollect mark h base root outHeap outNext outRoot
  machineHeap : SectorLisp.X86.MachineHeap final.bus.machine.arch outHeap outNext
  invariant : HeapInvariant outHeap outNext
  valueRepresents : Represents outHeap outRoot value
  oldAgree : OldAgree h outHeap mark
  rootWord : final.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr outRoot
  returned : final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+4)
  savedDx : final.bus.machine.arch.regs .dx = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2)
  sp : final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+6
  runtime : RuntimePatchesLoaded image final.bus.machine.arch
  code : CodeBytesLoaded image final.bus.machine.arch
  data : DataBytesLoaded image final.bus.machine.arch
  quiet : FullImageGcRecursiveEventQuiet before final
  continuation : FullImageGcCallerContinuationFrame before.bus.machine.arch final.bus.machine.arch

/-- Representation and finite resource bounds construct the exact canonical
source copy and the entire event execution. The semantic car-first profile
is derived from that copy, never from a separate successful machine trace. -/
theorem fullCompile_gc_heap_collect_event_refinement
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
        h outHeap mark base outNext steps root outRoot value events := by
  obtain ⟨result,final,steps,events,copyRun,run,core,machineHeap,invariant,tree,ax,ip,dx,sp,
    runtime,code,data,world,inputs,queue,cursor,quietFinal,continuation⟩ :=
    fullCompile_gc_caller_value_event_refinement profiles haltProfile waitProfile compiled pre valid represents
      (Nat.lt_succ_self _) heapBudget platform quiet
  have profile := AssemblyLisp.CarFirstHeapCollect.run represents copyRun
  have frame := SectorLisp.X86.copy_source_prefix_frame copyRun
    (C.regionClosed_initial (heapOrdered_oldClosed valid.ordered mark)) pre.staged.order (Nat.le_refl _)
  have agree : OldAgree h (C.compactHeap result.heap mark base (result.next-base)) mark := by
    intro a old
    rw [C.compactHeap_old result.heap mark base (result.next-base) a old]
    exact frame a (by have := pre.staged.order; omega)
  exact ⟨_,_,_,final,steps,events,run,core,profile,AssemblyLisp.car_first_heap_collect_erases profile,
    machineHeap,invariant,tree,agree,ax,ip,dx,sp,runtime,code,data,quietFinal,continuation⟩

/-- The constructed event endpoint matches an evaluator application profile
in all three identity-bearing outputs. Only the source profile is compared;
no successful machine endpoint is supplied as a premise. -/
theorem FullImageGcHeapCollectEventPost.agrees_with_profile
    {image : Image} {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    {before final : InputControl.State Memory} {h outHeap expectedHeap : Heap} {mark base outNext steps expectedNext : Nat}
    {root outRoot expectedRoot : Ptr} {value : Value} {events : List RunControl.Event}
    (post : FullImageGcHeapCollectEventPost image environment profiles haltProfile waitProfile before final
      h outHeap mark base outNext steps root outRoot value events)
    (source : AssemblyLisp.CarFirstHeapCollect mark h base root expectedHeap expectedNext expectedRoot) :
    outHeap = expectedHeap ∧ outNext = expectedNext ∧ outRoot = expectedRoot :=
  AssemblyLisp.car_first_heap_collect_unique post.profile source

end SlispCompiler.Correctness
