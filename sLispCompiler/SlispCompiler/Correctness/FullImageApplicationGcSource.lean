import SlispCompiler.Correctness.FullImageGcPaddingCollectionEvents
import SectorLisp.AssemblyConcreteHeapInvariant
import SectorLisp.AssemblyConcreteNames
import SectorLisp.AssemblyConcreteAtomicFrame

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Full concrete Evlis/Apply semantics, including READ/PRINT, derives GC's
source validity, atomic liveness and represented result from the INITIAL
full-image representation. No pre-GC validity/liveness/result is postulated. -/
theorem fullImage_application_gc_source_resources
    {image : Image} {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    {input middle current : AssemblyConcrete.RuntimeEvalState} {machine : SectorLisp.X86.State}
    {limit reserve address : Nat} {function arguments environment values result : Ptr}
    {firstEvents secondEvents : List SectorLisp.X86.BiosEvent} {policy : AssemblyConcrete.StackPolicy}
    (pre : FullImageCallPre image input machine limit reserve environment)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (expressionBound : SectorLisp.X86.PtrInHeap input.eval.data.next (.cell address))
    (cell : AssemblyLisp.fetch input.eval (.cell address) = some (function,arguments))
    (sequenced : AssemblyConcrete.Evlis readerContext printContext input arguments environment middle values firstEvents)
    (applied : AssemblyConcrete.Apply readerContext printContext middle function values environment current result secondEvents)
    (valueBudget : ∀ tree, Represents current.eval.data.heap result tree →
      4*(tree.depth+1) ≤ policy.gcReserve current result ∧ current.eval.data.next+tree.cells+1 < 8192) :
    SectorLisp.X86.RuntimeRecursiveInvariant current ∧
    Lisp.Keeps input.eval.data current.eval.data ∧
    OldPtr current.eval.data.next result ∧
    AssemblyLisp.AtomicFieldsBelow input.eval.data.next current.eval ∧
    AssemblyConcrete.GcStackFits policy current result ∧
    (∀ tree, Represents current.eval.data.heap result tree → current.eval.data.next+tree.cells+1 < 8192) ∧
    (∃ tree, Represents current.eval.data.heap result tree) := by
  have initialAtomic := SectorLisp.X86.runtime_rep_atomic_below pre.representation.runtime
  obtain ⟨valid,kept,rootLive,_,environmentLive,atomic,tree,represented⟩ :=
    AssemblyConcrete.application_pre_gc_invariant cell sequenced applied invariant.valid
      (SectorLisp.X86.ptr_in_heap_old expressionBound) (SectorLisp.X86.ptr_in_heap_old pre.environmentBound)
      (Nat.le_refl _) initialAtomic
  have names := Nat.le_trans (AssemblyConcrete.evlis_name_frame sequenced).1 (AssemblyConcrete.apply_name_frame applied).1
  have fields := (AssemblyConcrete.apply_atomic_fields applied).trans (AssemblyConcrete.evlis_atomic_fields sequenced)
  have currentInvariant := SectorLisp.X86.runtime_recursive_invariant_transport invariant valid names fields
  exact ⟨currentInvariant,kept,rootLive,atomic,⟨4*(tree.depth+1),⟨tree,represented,rfl⟩,(valueBudget tree represented).1⟩,
    fun tree represented => (valueBudget tree represented).2,tree,represented⟩

/-- At an actual full-image Apply return, complete source child semantics
now discharges the GC source/invariant/atomic/fuel premises. Actual returned
machine resources and raw slots remain the machine-induction interface. -/
theorem fullCompile_application_gc_source_event_refinement
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    {readerContext : AssemblyReader.ReaderContext} {printContext : AssemblyPrinter.PrintContext}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    {input middle current : AssemblyConcrete.RuntimeEvalState} {initial : SectorLisp.X86.State} {before : InputControl.State Memory}
    {limit parentReserve reserve address : Nat} {function arguments localEnvironment values result : Ptr}
    {firstEvents secondEvents : List SectorLisp.X86.BiosEvent} {policy : AssemblyConcrete.StackPolicy}
    (parent : FullImageCallPre image input initial limit parentReserve localEnvironment)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant input)
    (expressionBound : SectorLisp.X86.PtrInHeap input.eval.data.next (.cell address))
    (cell : AssemblyLisp.fetch input.eval (.cell address) = some (function,arguments))
    (sequenced : AssemblyConcrete.Evlis readerContext printContext input arguments localEnvironment middle values firstEvents)
    (applied : AssemblyConcrete.Apply readerContext printContext middle function values localEnvironment current result secondEvents)
    (pre : FullImageGcPaddingPre image current before.bus.machine.arch limit reserve)
    (valueBudget : ∀ tree, Represents current.eval.data.heap result tree →
      4*(tree.depth+1) ≤ policy.gcReserve current result ∧ current.eval.data.next+tree.cells+1 < 8192)
    (nativeReserve : 15904+policy.gcReserve current result ≤ reserve)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip = 440)
    (rootWord : before.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr result)
    (rootBound : SectorLisp.X86.PtrInHeap current.eval.data.next result)
    (savedMark : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) =
      SectorLisp.X86.encodeCell input.eval.data.next)
    (staticBound : image.initialHeap.size ≤ input.eval.data.next)
    (upper : (before.bus.machine.arch.regs .sp).toNat+5 < 32768)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ value outHeap outNext outRoot final steps events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (7+(4+steps+8)) before.bus.machine.arch final.bus.machine.arch ∧
      Represents current.eval.data.heap result value ∧
      AssemblyLisp.CarFirstHeapCollect input.eval.data.next current.eval.data.heap current.eval.data.next result outHeap outNext outRoot ∧
      Represents outHeap outRoot value ∧
      SectorLisp.X86.RuntimeSpareRep (AssemblyConcrete.runtimeCollect current outHeap outNext) final.bus.machine.arch limit ∧
      final.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr outRoot ∧
      final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+4) ∧
      final.bus.machine.arch.regs .dx = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+6 ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨currentInvariant,kept,rootLive,atomic,fits,capacity,represented⟩ :=
    fullImage_application_gc_source_resources parent invariant expressionBound cell sequenced applied valueBudget
  exact fullCompile_gc_padding_collection_events profiles haltProfile waitProfile compiled pre currentInvariant atomic fits
    nativeReserve capacity data entry rootWord rootBound savedMark kept.1 staticBound upper platform quiet

end SlispCompiler.Correctness
