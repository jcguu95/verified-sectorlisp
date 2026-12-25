import SlispCompiler.Correctness.FullImageNativeCmpAxQueue
import SlispCompiler.Correctness.FullNativeDispatchJump

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Compiler node bytes bind the event decoder's arbitrary immediate to the
actual median pointer; no preselected comparison result is required. -/
theorem NativeDispatchNodeCmpLoaded.event_bytes {image : Image} {machine : Machine} {pivot site : Nat}
    (loaded : NativeDispatchNodeCmpLoaded image machine.arch pivot site)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment) :
    FullImageNativeCmpAxBytes machine site (BitVec.ofNat 16 (32768+4*pivot)) := by
  let pointer := 32768+4*pivot
  have low : BusAccess.lowByte (BitVec.ofNat 16 pointer)=BitVec.ofNat 8 (pointer%256) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BusAccess.lowByte,BitVec.toNat_ofNat]
    omega
  have high : BusAccess.highByte (BitVec.ofNat 16 pointer)=BitVec.ofNat 8 (pointer/256%256) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BusAccess.highByte,BitVec.toNat_ofNat]
    omega
  have b0 := loaded 0 (BitVec.ofNat 8 0x3d) (by simp [nativeDispatchNodeCmpBytes,wordBytes])
  have b1 := loaded 1 (BitVec.ofNat 8 (pointer%256)) (by simp [nativeDispatchNodeCmpBytes,wordBytes,pointer])
  have b2 := loaded 2 (BitVec.ofNat 8 (pointer/256%256)) (by simp [nativeDispatchNodeCmpBytes,wordBytes,pointer])
  unfold FullImageNativeCmpAxBytes
  rw [cs]
  exact ⟨b0.trans (by rfl),b1.trans low.symm,b2.trans high.symm⟩

/-- A genuine compiler node CMP has a common event/Core successor with its
source, data and all caller stack words preserved. -/
theorem fullImage_native_dispatch_node_cmp_execution {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {pivot site limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (loaded : NativeDispatchNodeCmpLoaded image before.bus.machine.arch pivot site)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+3≤65536)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 site)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false (nativeDispatchNodeCmpInstruction pivot) 3 before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.prefetch=(fullImageNativeCmpAxConsumed false before.bus.machine site).prefetch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  exact fullImage_native_cmp_ax_execution false profiles haltProfile waitProfile pre data (loaded.event_bytes cs)
    fixed bound entry queue next (by intro impossible;cases impossible) platform ready


/-- The same node execution exposes the natural queue required by its next
branch, retaining the complete source/caller contract. -/
theorem fullImage_native_dispatch_node_cmp_successor {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {pivot site limit reserve : Nat} {localEnvironment : Ptr} {opcode : Byte}
    {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (loaded : NativeDispatchNodeCmpLoaded image before.bus.machine.arch pivot site)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+4≤65536)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=[]) (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 site)
    (nextByte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs)
      (BitVec.ofNat 16 (site+3)))=opcode)
    (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false (nativeDispatchNodeCmpInstruction pivot) 3 before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.prefetch.bytes=(if site%2=0 then [opcode] else []) ∧
      final.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+3+(if site%2=0 then 1 else 0)) ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  obtain ⟨final,event,run,core,arch,common,dataFinal,prefetch,words,control⟩ :=
    fullImage_native_dispatch_node_cmp_execution profiles haltProfile waitProfile pre data loaded cs fixed (by omega) entry queue next platform ready
  obtain ⟨bytes,cursor⟩ := fullImage_native_cmp_ax_fresh_queue before.bus.machine site opcode fixed bound nextByte
  exact ⟨final,event,run,core,arch,common,dataFinal,by rw [prefetch];exact bytes,by rw [prefetch];exact cursor,words,control⟩

end SlispCompiler.Correctness
