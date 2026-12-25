import SlispCompiler.Correctness.FullImageCompileNodeRoutesEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Real CMP flags choose exactly the source cell's equality/order route;
the explicit pointer capacity excludes wrapping the source address. -/
theorem fullImage_native_node_source_selection (machine : ArchitecturalState) (cell node body left right : Nat)
    (cellBound : cell<8192) (nodeBound : node<8192)
    (ax : machine.regs .ax=BitVec.ofNat 16 (32768+4*cell)) :
    fullImageNativeNodeCount node machine=(if cell=node then 3 else if cell<node then 5 else 6) ∧
    fullImageNativeNodeTarget node body left right machine=(if cell=node then body else if cell<node then left else right) := by
  have pointer : machine.regs .ax=BitVec.ofNat 16 (32768+4*node) ↔ cell=node := by
    rw [ax]
    constructor
    · intro same
      have numeric := congrArg BitVec.toNat same
      simp only [BitVec.toNat_ofNat] at numeric
      omega
    · intro same;rw [same]
  have zero : (nativeDispatchNodeAfterCmp node machine).flags.zero=true ↔ cell=node :=
    (nativeDispatchNode_cmp_zero node machine).trans pointer
  have carry : (nativeDispatchNodeAfterCmp node machine).flags.carry=true ↔ cell<node := by
    rw [nativeDispatchNodeAfterCmp,nativeDispatchNode_cmp_carry,ax]
    simp only [BitVec.toNat_ofNat]
    omega
  cases zf : (nativeDispatchNodeAfterCmp node machine).flags.zero
  · have unequal : cell≠node := by intro same;have := zero.mpr same;rw [zf] at this;cases this
    cases cf : (nativeDispatchNodeAfterCmp node machine).flags.carry
    · have above : ¬cell<node := by intro below;have := carry.mpr below;rw [cf] at this;cases this
      simp [fullImageNativeNodeCount,fullImageNativeNodeTarget,zf,cf,unequal,above]
    · have below : cell<node := carry.mp cf
      simp [fullImageNativeNodeCount,fullImageNativeNodeTarget,zf,cf,unequal,below]
  · have equal : cell=node := zero.mp zf
    simp [fullImageNativeNodeCount,fullImageNativeNodeTarget,zf,equal]

/-- Complete actual node execution follows the source cell's order and keeps
all source/caller data and the fresh continuation boundary. -/
theorem fullImage_native_node_source_routes_events {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {cell node site body left right limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (block : NativeDispatchNodePrefixLoaded image before.bus.machine.arch node site body)
    (route : NativeDispatchRootBelowRightLoaded image before.bus.machine.arch site left right)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+22≤65536)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 site)
    (cellBound : cell<8192) (nodeBound : node<8192)
    (ax : before.bus.machine.arch.regs .ax=BitVec.ofNat 16 (32768+4*cell))
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps (if cell=node then 3 else if cell<node then 5 else 6) before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.setIp (nativeDispatchNodeAfterCmp node before.bus.machine.arch)
        (BitVec.ofNat 16 (if cell=node then body else if cell<node then left else right)) ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨count,target⟩ := fullImage_native_node_source_selection before.bus.machine.arch cell node body left right cellBound nodeBound ax
  obtain ⟨final,events,run,core,arch,common,loaded,words,quiet⟩ :=
    fullImage_native_node_routes_events profiles haltProfile waitProfile pre data block route cs fixed bound entry queue next platform ready
  rw [count] at core
  rw [target] at arch
  exact ⟨final,events,run,core,arch,common,loaded,words,quiet⟩

end SlispCompiler.Correctness
