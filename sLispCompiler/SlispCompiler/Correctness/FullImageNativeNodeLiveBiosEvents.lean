import SlispCompiler.Correctness.FullImageNativeNodeRoutesLiveEvents
import SlispCompiler.Correctness.FullImageNativeNodeBiosEvents
import SlispCompiler.Correctness.FullImageNativeFallbackLiveControl
import SlispCompiler.Correctness.FullImageNativeLiveReadControl
import SlispCompiler.Correctness.FullImageCompileLabel5ExecutionLiveBiosEvents
import SlispCompiler.Correctness.FullImageEvalGuard3LiveBiosEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/- Actual current-resource execution; initial heap snapshot is not an execution premise.
Aided by Muse Spark and Codex. -/
theorem fullImage_native_node_routes_live_bios_events {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {node site body left right limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    
    (block : NativeDispatchNodePrefixLoaded image before.bus.machine.arch node site body)
    (route : NativeDispatchRootBelowRightLoaded image before.bus.machine.arch site left right)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+22≤65536)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 site)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (fullImageNativeNodeCount node before.bus.machine.arch) before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution (fullImageNativeNodeCount node before.bus.machine.arch) before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=SectorLisp.X86.setIp (nativeDispatchNodeAfterCmp node before.bus.machine.arch)
        (BitVec.ofNat 16 (fullImageNativeNodeTarget node body left right before.bus.machine.arch)) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨final,events,execution,core,arch,common,words,quiet⟩ :=
    fullImage_native_node_routes_live_events profiles haltProfile waitProfile pre  block route cs fixed bound entry queue next platform ready
  have cpu := fullImage_native_node_cpu_routes block route cs bound entry
  have bios : SectorLisp.X86.BiosExecution (fullImageNativeNodeCount node before.bus.machine.arch) before.bus.machine.arch final.bus.machine.arch world world [] := by
    rw [arch];exact SectorLisp.X86.bios_execution_base_steps cpu world
  exact ⟨final,events,execution,core,bios,arch,common,words,quiet⟩

end SlispCompiler.Correctness
