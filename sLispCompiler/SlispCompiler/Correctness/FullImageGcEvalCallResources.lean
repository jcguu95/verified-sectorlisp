import SlispCompiler.Correctness.FullImageGcHeapCollectEvents
import SlispCompiler.Correctness.FullImageCallPre
import SectorLisp.X86.RuntimeRecursiveInvariant
import SectorLisp.AssemblyConcreteGcStack

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- The common full-image call representation derives initial staging and
the native GC stack allowance. The real raw448/root/saved-mark slots and
their enclosing stack bounds remain concrete caller obligations. -/
theorem FullImageCallPre.gc_caller_pre
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : SectorLisp.X86.State} {limit reserve mark fuel : Nat} {environment root : Ptr}
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before limit reserve environment)
    (data : DataBytesLoaded image before) (ip : before.ip = 448)
    (rootWord : before.regs .ax = SectorLisp.X86.encodePtr root)
    (rootBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next root)
    (savedMark : SectorLisp.X86.loadWord before .ss (before.regs .sp) = SectorLisp.X86.encodeCell mark)
    (order : mark ≤ semantic.eval.data.next) (staticBound : image.initialHeap.size ≤ mark)
    (upper : (before.regs .sp).toNat+5 < 32768)
    (nativeReserve : 15904+4*fuel ≤ reserve) :
    FullImageGcCallerPre image before semantic.eval.data.heap mark semantic.eval.data.next root fuel := by
  have segment := (fullCompile_loaderCertificate compiled).addresses.dataSegment
  refine ⟨SectorLisp.X86.initial_stagedHeap pre.representation.runtime.evaluation.heap order,
    pre.runtimeWrites,pre.nativeCode,data,pre.codeSegment,ip,?_,?_,rootWord,rootBound,savedMark,
    pre.bx,pre.direction,?_,upper,staticBound⟩
  · rw [pre.stackSegment,segment]; rfl
  · rw [pre.extraSegment,segment]; rfl
  · unfold FullImageGcRecursiveStackBudget
    have lower := pre.room.lower
    omega

/-- Existing semantic GC-stack policy and recursive validity construct the
represented source value, native fuel allowance and successful canonical
event collection. No source-copy or machine-history success is an input.
The native guard reserve and actual caller slots are explicitly owned. -/
theorem fullCompile_gc_eval_call_event_refinement
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text = .ok image)
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve mark : Nat} {localEnvironment root : Ptr} {policy : AssemblyConcrete.StackPolicy}
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant semantic)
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
        semantic.eval.data.heap outHeap mark semantic.eval.data.next outNext steps root outRoot value events := by
  obtain ⟨gcReserve,⟨value,represented,allowance⟩,covered⟩ := fits
  have fuelReserve : 15904+4*(value.depth+1) ≤ reserve := by
    rw [allowance] at covered
    omega
  have caller := pre.gc_caller_pre compiled data ip rootWord rootBound savedMark order staticBound upper fuelReserve
  obtain ⟨outHeap,outNext,outRoot,final,steps,events,post⟩ :=
    fullCompile_gc_heap_collect_event_refinement profiles haltProfile waitProfile compiled caller
      invariant.valid represented (capacity value represented) platform quiet
  exact ⟨value,outHeap,outNext,outRoot,final,steps,events,post⟩

end SlispCompiler.Correctness
