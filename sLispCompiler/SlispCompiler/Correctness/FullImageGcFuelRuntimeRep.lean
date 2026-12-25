import SlispCompiler.Correctness.FullImageGcHeapCollectFuelEvents
import SlispCompiler.Correctness.FullImageGcEvalCallResources
import SectorLisp.X86.AssemblyFrame

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The SAME complete collection endpoint reconstructs atomic fields, raw BP,
the carried symbol scan and inclusive READ spare bytes. Initial representation
and source atomic liveness are inputs; output representation is derived. -/
theorem fullImageGc_fuel_runtime_spare_rep
    {image : Image} {environment : InterruptLifecycle.Environment Memory} {profiles : ExecutionData.Profiles}
    {haltProfile : InputControl.HaltTrapProfile} {waitProfile : InputControl.WaitResumeProfile}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before final : InputControl.State Memory}
    {outHeap : Heap} {mark outNext steps limit reserve : Nat} {root outRoot localEnvironment : Ptr}
    {value : Value} {events : List RunControl.Event}
    (post : FullImageGcHeapCollectEventPost image environment profiles haltProfile waitProfile before final
      semantic.eval.data.heap outHeap mark semantic.eval.data.next outNext steps root outRoot value events)
    (frame : ∀ p : Address, SectorLisp.X86.CollectionOutside before.bus.machine.arch mark
      (semantic.eval.data.next+value.cells) (value.depth+1) p →
      final.bus.machine.arch.memory p = before.bus.machine.arch.memory p)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant semantic)
    (live : AssemblyLisp.AtomicFieldsBelow mark semantic.eval)
    (covered : 4*(value.depth+1) ≤ reserve) :
    SectorLisp.X86.RuntimeSpareRep (AssemblyConcrete.runtimeCollect semantic outHeap outNext)
      final.bus.machine.arch limit := by
  have segments := post.continuation.segments
  have spacing := pre.room.spare
  have frontier := pre.representation.spare.ordered
  have namesFloor : semantic.finish+1 ≤ (before.bus.machine.arch.regs .sp).toNat-4*(value.depth+1) := by omega
  have spareFloor : limit+1 ≤ (before.bus.machine.arch.regs .sp).toNat-4*(value.depth+1) := by omega
  have fields : ∀ symbol car cdr, semantic.eval.atomicFields symbol = some (car,cdr) →
      symbol+3 < semantic.finish+1 ∧ OldPtr mark car ∧ OldPtr mark cdr := by
    intro symbol car cdr found
    exact ⟨by have := invariant.fieldsBefore symbol car cdr found; omega,live symbol car cdr found⟩
  obtain ⟨tree,result,represented,copied,heapEq,nextEq,rootEq⟩ := AssemblyLisp.car_first_heap_collect_result post.profile
  have order : mark ≤ outNext := by rw [nextEq]; omega
  have evaluation := SectorLisp.X86.eval_memory_collection pre.representation.runtime.evaluation post.machineHeap
    fields order frame segments post.continuation.bp namesFloor
  have runtime := SectorLisp.X86.runtime_collection_rep pre.representation.runtime evaluation frame segments namesFloor
  have spare : SectorLisp.X86.ReaderSpareBytes final.bus.machine.arch semantic.finish limit := by
    apply SectorLisp.X86.reader_spare_byte_frame pre.representation.spare segments
    intro offset above below
    simpa only [segments] using (SectorLisp.X86.gc_collection_frame_symbol_byte frame segments
      pre.representation.runtime.evaluation.heap.ds spareFloor (by omega : offset < limit+1))
  exact ⟨runtime,spare⟩

/-- Existing semantic GC policy, native reserve and concrete caller slots
construct a legal car-first event collection AND its full runtime/spare
representation. No successful copy/machine history or output representation
is supplied by the environment. -/
theorem fullCompile_gc_eval_runtime_fuel_event_refinement
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text = .ok image)
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve mark : Nat} {localEnvironment root : Ptr} {policy : AssemblyConcrete.StackPolicy}
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant semantic)
    (live : AssemblyLisp.AtomicFieldsBelow mark semantic.eval)
    (fits : AssemblyConcrete.GcStackFits policy semantic root)
    (nativeReserve : 15904+policy.gcReserve semantic root ≤ reserve)
    (capacity : ∀ value, Represents semantic.eval.data.heap root value → semantic.eval.data.next+value.cells+1 < 8192)
    (data : DataBytesLoaded image before.bus.machine.arch) (ip : before.bus.machine.arch.ip = 448)
    (rootWord : before.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr root)
    (rootBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next root)
    (savedMark : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) = SectorLisp.X86.encodeCell mark)
    (order : mark ≤ semantic.eval.data.next) (staticBound : image.initialHeap.size ≤ mark)
    (upper : (before.bus.machine.arch.regs .sp).toNat+5 < 32768)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ value outHeap outNext outRoot final steps events,
      FullImageGcHeapCollectEventPost image environment profiles haltProfile waitProfile before final
        semantic.eval.data.heap outHeap mark semantic.eval.data.next outNext steps root outRoot value events ∧
      SectorLisp.X86.RuntimeSpareRep (AssemblyConcrete.runtimeCollect semantic outHeap outNext)
        final.bus.machine.arch limit := by
  obtain ⟨gcReserve,⟨value,represented,allowance⟩,covered⟩ := fits
  have fuelReserve : 15904+4*(value.depth+1) ≤ reserve := by
    rw [allowance] at covered
    omega
  have caller := pre.gc_caller_pre compiled data ip rootWord rootBound savedMark order staticBound upper fuelReserve
  obtain ⟨outHeap,outNext,outRoot,final,steps,events,post,frame⟩ :=
    fullCompile_gc_heap_collect_fuel_event_refinement profiles haltProfile waitProfile compiled caller
      invariant.valid represented (capacity value represented) platform quiet
  exact ⟨value,outHeap,outNext,outRoot,final,steps,events,post,
    fullImageGc_fuel_runtime_spare_rep post frame pre invariant live (by omega)⟩

end SlispCompiler.Correctness
