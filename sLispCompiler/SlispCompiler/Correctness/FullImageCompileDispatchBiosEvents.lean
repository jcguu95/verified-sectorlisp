import SlispCompiler.Correctness.FullImageNativeDispatchTreeBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Actual Full.compile/contextual assembler certificates provide all native
CPU decoder/routes and arbitrary-depth SAME event/Core/BiosExecution for
every AX. Empty external observations follow from the actual CPU trace. -/
theorem fullCompile_native_dispatch_bios_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {start : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (found : lookupLabel image.labels (Full.dispatchLabel (List.range image.initialHeap.size))=.ok start)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 start)
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 start)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final count events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps count before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution count before.bus.machine.arch final.bus.machine.arch world world [] ∧
      SectorLisp.X86.observeBiosEvents world []=some world ∧
      FullImageNativeDispatchResult image (fullImageNativeWordSearch (image.initialHeap.size+1) (List.range image.initialHeap.size) (before.bus.machine.arch.regs .ax)) final.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧
      final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨items,subtreeCode,outerBefore,outerAfter,external,tree,occurs,assembled⟩ := fullCompile_dispatchTreeAssembly compiled
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,count,events,execution,core,bios,result,common,loaded,regs,segments,memory,words,quiet⟩ :=
    fullImage_native_dispatch_tree_bios_events world profiles haltProfile waitProfile tree occurs assembled
    (fullCompile_loaderCertificate compiled).addresses.codeBound (by intro node member;exact List.mem_range.mp member)
    pre data pre.nativeCode pre.codeSegment fixed found entry queue next platform ready

  exact ⟨final,count,events,execution,core,bios,SectorLisp.X86.bios_execution_observed bios,result,common,loaded,regs,segments,memory,words,quiet⟩

end SlispCompiler.Correctness
