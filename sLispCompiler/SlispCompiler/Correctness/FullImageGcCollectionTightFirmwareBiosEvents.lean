import SlispCompiler.Correctness.FullImageGcPaddingCollectionTightFrameBiosEvents
import SlispCompiler.Correctness.FullImageGcFirmwareMemoryFrame
/- Actual direct448 tight collection/move/return also constructs an external
RAM frame and preserves the loaded BIOS bytes at the same source-collected
endpoint. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
theorem fullCompile_gc_collection_tight_firmware_bios_events
    {text : String} {image : Image} {environment : InterruptLifecycle.Environment Memory}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text = .ok image)
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve mark : Nat} {root : Ptr} {policy : AssemblyConcrete.StackPolicy}
    (pre : FullImageGcPaddingPre image semantic before.bus.machine.arch limit reserve)
    (invariant : SectorLisp.X86.RuntimeRecursiveInvariant semantic)
    (live : AssemblyLisp.AtomicFieldsBelow mark semantic.eval)
    (fits : AssemblyConcrete.GcStackFits policy semantic root)
    (nativeReserve : 15904+policy.gcReserve semantic root ≤ reserve)
    (capacity : ∀ value, Represents semantic.eval.data.heap root value → semantic.eval.data.next+value.cells < 8192)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch) (entry : before.bus.machine.arch.ip = 448)
    (rootWord : before.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr root)
    (rootBound : SectorLisp.X86.PtrInHeap semantic.eval.data.next root)
    (savedMark : SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) = SectorLisp.X86.encodeCell mark)
    (order : mark ≤ semantic.eval.data.next) (staticBound : image.initialHeap.size ≤ mark)
    (upper : (before.bus.machine.arch.regs .sp).toNat+5 < 32768)
    (platform : environment.platform = OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ value outHeap outNext outRoot final steps events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (4+steps+8) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.RuntimeCore.Steps (4+steps+8) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (4+steps+8) before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      Represents semantic.eval.data.heap root value ∧
      AssemblyLisp.CarFirstHeapCollect mark semantic.eval.data.heap semantic.eval.data.next root outHeap outNext outRoot ∧
      Represents outHeap outRoot value ∧
      SectorLisp.X86.RuntimeSpareRep (AssemblyConcrete.runtimeCollect semantic outHeap outNext) final.bus.machine.arch limit ∧
      final.bus.machine.arch.regs .ax = SectorLisp.X86.encodePtr outRoot ∧
      final.bus.machine.arch.ip = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+4) ∧
      final.bus.machine.arch.regs .dx = SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp+2) ∧
      final.bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp+6 ∧
      RuntimePatchesLoaded image final.bus.machine.arch ∧
      CodeBytesLoaded image final.bus.machine.arch ∧
      PatchedRuntimeCodeLoaded image final.bus.machine.arch ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      FullImageGcCallerContinuationFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageGcRecursiveEventQuiet before final ∧
      FullImageFirmwareMemoryFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch := by
  obtain ⟨gcReserve,⟨value,represented,allowance⟩,covered⟩ := fits
  have fuelReserve : 15904+4*(value.depth+1)≤reserve := by rw [allowance] at covered;omega
  have segment := (fullCompile_loaderCertificate compiled).addresses.dataSegment
  have caller : FullImageGcCallerPre image before.bus.machine.arch semantic.eval.data.heap mark semantic.eval.data.next root (value.depth+1) := by
    refine ⟨SectorLisp.X86.initial_stagedHeap pre.representation.runtime.evaluation.heap order,pre.runtimeWrites,pre.nativeCode,data,
      pre.codeSegment,entry,?_,?_,rootWord,rootBound,savedMark,pre.bx,pre.direction,?_,upper,staticBound⟩
    · rw [pre.stackSegment,segment];rfl
    · rw [pre.extraSegment,segment];rfl
    · unfold FullImageGcRecursiveStackBudget
      have lower : 512+reserve≤(before.bus.machine.arch.regs .sp).toNat := pre.room.lower
      omega
  obtain ⟨outHeap,outNext,outRoot,final,steps,events,post,gcCpu,gcBios,fuelFrame⟩ :=
    fullCompile_gc_heap_collect_tight_fuel_bios_event_refinement biosWorld profiles haltProfile waitProfile compiled caller
      invariant.valid represented (capacity value represented) platform quiet
  have collected := fullImageGc_fuel_runtime_spare_rep_of_resources post fuelFrame pre.representation pre.room invariant live (by omega)
  have patchedFinal : PatchedRuntimeCodeLoaded image final.bus.machine.arch := by
    obtain ⟨bytes,members,loaded⟩ := pre.patchedRuntime
    exact ⟨bytes,members,fun offset inside => post.runtime offset (bytes offset) (members offset inside)⟩
  have frame := fullImage_gc_firmware_memory_frame (Nat.le_of_lt (capacity value represented)) fuelFrame
  exact ⟨value,outHeap,outNext,outRoot,final,steps,events,post.execution,post.trace,
    fullImageGc_silent_bios_cpu gcBios,gcBios,represented,post.profile,post.valueRepresents,collected,
    post.rootWord,post.returned,post.savedDx,post.sp,post.runtime,post.code,patchedFinal,post.data,post.continuation,post.quiet,frame,frame.teletype stub⟩
end SlispCompiler.Correctness
