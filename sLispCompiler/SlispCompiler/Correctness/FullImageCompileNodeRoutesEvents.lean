import SlispCompiler.Correctness.FullImageNativeNodeRoutesEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Every successful compiler heap member supplies all native node routes
and their real body/child labels, with SAME event/Core/source execution. -/
theorem fullCompile_native_node_routes_events {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (compiled : Full.compile text=.ok image) (nodeBound : node<image.initialHeap.size)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (found : lookupLabel image.labels (50000+node)=.ok site)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 site)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ leftNodes rightNodes body left right,
      lookupLabel image.labels (1000+node)=.ok body ∧
      lookupLabel image.labels (Full.dispatchLabel leftNodes)=.ok left ∧
      lookupLabel image.labels (Full.dispatchLabel rightNodes)=.ok right ∧
      ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (fullImageNativeNodeCount node before.bus.machine.arch) before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.setIp (nativeDispatchNodeAfterCmp node before.bus.machine.arch)
        (BitVec.ofNat 16 (fullImageNativeNodeTarget node body left right before.bus.machine.arch)) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨leftNodes,rightNodes,selected,body,left,right,selectedFound,bodyFound,leftFound,rightFound,bound,block,route⟩ :=
    fullCompile_dispatchMember_node_loaded compiled nodeBound code
  have same : selected=site := by rw [found] at selectedFound;exact Except.ok.inj selectedFound.symm
  subst selected
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  exact ⟨leftNodes,rightNodes,body,left,right,bodyFound,leftFound,rightFound,
    fullImage_native_node_routes_events profiles haltProfile waitProfile pre data block route cs fixed bound entry queue next platform ready⟩

end SlispCompiler.Correctness
