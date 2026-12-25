import SlispCompiler.Correctness.FullImageRead182RuntimeCode
import SlispCompiler.Correctness.FullImageNativeCallLiveExecutionResourceBiosEvents
import SlispCompiler.Correctness.FullImagePrintBootWordKeyboardFrame
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SlispCompiler.Correctness.FullImageGetTokenMemoryFrameTransport
import SlispCompiler.Correctness.FullImageTokenBoundaryFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- The actual original READ182 CALL enters patched86, charges only its real
return word185, and preserves full source resources, InputControl and keyboard.
It does not assert DX still encodes the caller environment.
Aided by Muse Spark and Codex. -/
theorem fullCompile_read182_live_source_keyboard_call_events
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {limit reserve childReserve : Nat} {keyboardCursor : SectorLisp.X86.Word}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (covered : 2+childReserve≤reserve)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (entry : before.bus.machine.arch.ip=182)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.RuntimeCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch=nativeNearCallState before.bus.machine.arch 182 86 ∧
      final.bus.machine.arch.ip=86 ∧ final.bus.machine.arch.regs .sp=before.bus.machine.arch.regs .sp-2 ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ss (final.bus.machine.arch.regs .sp)=185 ∧
      (∀ register,register≠.sp → final.bus.machine.arch.regs register=before.bus.machine.arch.regs register) ∧
      SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit childReserve ∧
      FullImageKeyboardMemoryFrame before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffe=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffe ∧
      SectorLisp.X86.loadWord final.bus.machine.arch .ds 0xfffc=SectorLisp.X86.loadWord before.bus.machine.arch .ds 0xfffc ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  have loaded := fullCompile_read182_call_loaded compiled pre.runtimeWrites
  have fixed : before.bus.machine.arch.segments .cs=0x2000 := by
    rw [pre.codeSegment,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  obtain ⟨final,events,run,cpu,core,bios,arch,ip,sp,saved,queue,cursor,worldFrame,inputs,common,words,finalQuiet⟩ :=
    fullImage_native_call_live_execution_resource_bios_events false world profiles haltProfile waitProfile
      compiled pre covered loaded pre.codeSegment fixed (by decide) entry quiet.queue
      (by simpa [entry] using quiet.cursor) (by simp) platform quiet.toNativeReady
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have lower : 2≤(before.bus.machine.arch.regs .sp).toNat := by have := pre.room.lower;omega
  have offset : (before.bus.machine.arch.regs .sp-2).toNat=(before.bus.machine.arch.regs .sp).toNat-2 :=
    SectorLisp.X86.word_decrement_toNat _ 2 lower
  have upper : (before.bus.machine.arch.regs .sp-2).toNat+1<32768 := by
    rw [offset];have := pre.room.upper;omega
  have stored := fullImage_teletype_stub_stack_store stub ss upper (185 : SectorLisp.X86.Word)
  have stubFinal : FullImageTeletypeStubLoaded final.bus.machine.arch := stored.memory_frame (by rw [arch];rfl)
  have keyboardStored := keyboard.boot_word (offset:=before.bus.machine.arch.regs .sp-2)
    (value:=(185 : SectorLisp.X86.Word)) ss (by omega)
  have keyboardFinal : FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor :=
    keyboardStored.memory_frame (by rw [arch];rfl)
  have identity : FullImageKeyboardMemoryFrame before.bus.machine.arch before.bus.machine.arch := ⟨rfl,fun _ _ _ => rfl⟩
  have frame := identity.source_call arch ss lower rfl
  have registers : ∀ register,register≠.sp → final.bus.machine.arch.regs register=before.bus.machine.arch.regs register := by
    rw [arch];exact (native_nearCall_state_frame before.bus.machine.arch 182 86).2.2.2.2.1
  have pending : SectorLisp.X86.readByteReg final.bus.machine.arch .dl=SectorLisp.X86.readByteReg before.bus.machine.arch .dl := by
    simp only [SectorLisp.X86.readByteReg,SectorLisp.X86.byteRegWord,SectorLisp.X86.byteRegHigh,
      registers .dx (by decide)]
  exact ⟨final,events,run,cpu,core,bios,arch,ip,sp,saved,registers,pending,common,frame,frame.buffer_word pre,frame.stack_boundary_word pre,words,
    finalQuiet,stubFinal,keyboardFinal⟩
end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullCompile_read182_live_source_keyboard_call_events
