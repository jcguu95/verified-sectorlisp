import SlispCompiler.Correctness.FullImageNativeRamMovFrames
import SlispCompiler.Correctness.FullImageNativeCmpAxFrames
import SlispCompiler.Correctness.FullImageNativeJneFrames

/- Execution uses the current semantic heap representation in FullImageCallPre.
The loader's complete initial data snapshot is kept unchanged. These separate
live-resource theorems do not require or claim that snapshot after mutation.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- A changed byte covered by the original data image invalidates the complete
initial snapshot, even if the current semantic heap remains represented. -/
theorem dataBytesLoaded_incompatible_changed_byte
    {image : Image} {machine : SectorLisp.X86.State} {offset : Nat} {byte : Byte}
    (member : (offset,byte) ∈ image.dataBytes)
    (changed : machine.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.layout.segment) (BitVec.ofNat 16 offset)) ≠ byte) :
    ¬ DataBytesLoaded image machine := by
  intro loaded
  exact changed (loaded offset byte member)

/-- Actual fresh/queued execution preserves the current heap, native and
patched code, stack resources, memory, segments and event readiness. -/
theorem fullImage_native_ram_mov_live_execution (queued : Bool) {site : Nat} {kind : FullImageNativeRamMovKind}
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (bytes : FullImageNativeRamMovBytes kind before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+4≤65536) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x8b] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.RuntimeCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false (fullImageNativeRamMovInstruction kind) 4 before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧
      final.bus.machine.prefetch=(fullImageNativeFourConsumed queued before.bus.machine site).prefetch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  let final := fullImageNativeRamMovReturned kind queued profiles site before
  have run := fullImage_native_ram_mov_event_step kind queued profiles haltProfile waitProfile bytes fixed bound queue next oddQueued platform ready
  have core := fullImage_native_ram_mov_returned_core kind queued profiles site before bytes entry
  have cpu := fullImage_native_ram_mov_returned_cpu kind queued profiles site before bytes entry
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_native_ram_mov_returned_frame profiles queued site kind before
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [arch];rfl
  have common := pre.readonly_register_frame memory segments
    (by rw [regs];rfl) (by rw [regs];rfl) (by rw [regs];rfl)
    (by rw [regs];rfl) (by rw [regs];rfl) direction
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  exact ⟨final,_,run,core,cpu,arch.trans (fullImage_native_ram_mov_arch _ _),common,memory,segments,prefetch,words,
    fullImage_native_ram_mov_returned_ready queued profiles site kind before ready⟩


/-- Actual fresh/queued execution preserves the current heap, native and
patched code, stack resources, memory, segments and event readiness. -/
theorem fullImage_native_cmp_ax_live_execution (queued : Bool) {site : Nat} {immediate : Word}
    {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (bytes : FullImageNativeCmpAxBytes before.bus.machine site immediate)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+3≤65536) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x3d] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false (.compareWordImmediate .ax immediate) 3 before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧
      final.bus.machine.prefetch=(fullImageNativeCmpAxConsumed queued before.bus.machine site).prefetch ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  let final := fullImageNativeCmpAxReturned queued profiles site immediate before
  have run := fullImage_native_cmp_ax_event_step queued profiles haltProfile waitProfile bytes fixed bound queue next oddQueued ready.owner
    platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_native_cmp_ax_returned_core queued profiles site immediate before bytes entry
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_native_cmp_ax_returned_frame profiles queued site immediate before
  have direction : final.bus.machine.arch.flags.direction=before.bus.machine.arch.flags.direction := by rw [arch];rfl
  have common := pre.readonly_control memory segments regs direction
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  exact ⟨final,_,run,core,arch.trans (fullImage_native_cmp_ax_arch _ _),common,memory,segments,prefetch,words,
    fullImage_native_cmp_ax_returned_ready queued profiles site immediate before ready⟩


/-- Actual fresh/queued execution preserves the current heap, native and
patched code, stack resources, memory, segments and event readiness. -/
theorem fullImage_native_jne_live_execution (queued : Bool)
    {site : Nat} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {limit reserve : Nat} {localEnvironment : Ptr} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (bytes : FullImageNativeJneBytes  before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : site+2≤65536) (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 site)
    (queue : before.bus.machine.prefetch.bytes=if queued then [0x75] else [])
    (next : before.bus.machine.prefetch.nextOffset=BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued=true → site%2=1) (platform : environment.platform=OperandBus.ramPlatform) (ready : FullImageNativeEventReady before before) :
    ∃ final : InputControl.State Memory, ∃ event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      final.bus.machine.arch=SectorLisp.X86.RuntimeCore.execute false fullImageNativeJneInstruction 2 before.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.memory = before.bus.machine.arch.memory ∧
      final.bus.machine.arch.segments = before.bus.machine.arch.segments ∧
      final.bus.machine.prefetch=(if fullImageNativeJneTaken before.bus.machine.arch then
        {bytes := [],nextOffset := (fullImageNativeJneArch  before.bus.machine.arch).ip}
        else (fullImageNativeJneConsumed queued before.bus.machine site).prefetch) ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageNativeEventReady before final := by
  let final := fullImageNativeJneReturned  queued profiles site before
  have run := fullImage_native_jne_event_step  queued profiles haltProfile waitProfile bytes fixed bound queue next oddQueued ready.owner
    platform ready.world ready.running ready.noReset ready.previousReset ready.boundary ready.idle ready.acknowledge ready.decision
  have core := fullImage_native_jne_returned_core  queued profiles site before bytes entry
  obtain ⟨arch,regs,segments,memory,flags,world,inputs⟩ := fullImage_native_jne_returned_frame  queued profiles site before
  have common := pre.readonly_control memory segments regs (by rw [flags])
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [memory,segments]
  exact ⟨final,_,run,core,arch.trans (fullImage_native_jne_arch _),common,memory,segments,
    fullImage_native_jne_returned_queue  queued profiles site before,words,fullImage_native_jne_returned_ready  queued profiles site before ready⟩


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.dataBytesLoaded_incompatible_changed_byte
#print axioms SlispCompiler.Correctness.fullImage_native_ram_mov_live_execution
#print axioms SlispCompiler.Correctness.fullImage_native_cmp_ax_live_execution
#print axioms SlispCompiler.Correctness.fullImage_native_jne_live_execution
