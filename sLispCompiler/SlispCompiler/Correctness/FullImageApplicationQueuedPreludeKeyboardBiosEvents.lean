import SlispCompiler.Correctness.FullImageApplicationQueuedPreludeBiosEvents
import SlispCompiler.Correctness.FullImageFirmwareKeyboardFrame
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
/- The real runtime application429 prelude has four bounded stack stores.
Its actual memory frame preserves firmware, including with queued PUSH DX.
Aided by Muse Spark and Codex. -/
theorem fullImage_application_prep4_keyboard_firmware_frame
    {st : SectorLisp.X86.State} (entry : st.ip=429) (ss : st.segments .ss=0x7c0)
    (lower : 520≤(st.regs .sp).toNat) (upper : (st.regs .sp).toNat+1<32768) :
    FullImageFirmwareMemoryFrame st (SectorLisp.X86.evalApplicationPrep4 st) := by
  intro point outside
  exact SectorLisp.X86.eval_application_prep_byte_frame entry ss lower upper (by rcases outside with before | after <;> omega)

theorem fullCompile_application_queued_prelude4_keyboard_bios_events
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State Memory} {headerStart : SectorLisp.X86.State}
    {limit reserve childReserve : Nat} {keyboardCursor : SectorLisp.X86.Word} {function arguments localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment Memory}
    (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch biosWorld keyboardCursor)
    (application : FullImageEvalApplicationEntryPost image semantic.eval headerStart before.bus.machine.arch function arguments)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (nativeReserve : 15912≤reserve) (covered : 8+childReserve≤reserve)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0x52 429 430) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      final.bus.machine.arch=SectorLisp.X86.evalApplicationPrep4 before.bus.machine.arch ∧
      FullImageEvalApplicationEvlisPre image semantic.eval before.bus.machine.arch final.bus.machine.arch function arguments localEnvironment ∧
      FullImageCallPre image semantic final.bus.machine.arch limit childReserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      (∀ offset : Word,(before.bus.machine.arch.regs .sp).toNat≤offset.toNat → offset.toNat+1<32768 →
        SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageFirmwareMemoryFrame before.bus.machine.arch final.bus.machine.arch ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch ∧ FullImageKeyboardEnvironment final.bus.machine.arch biosWorld keyboardCursor := by
  obtain ⟨final,events,run,core,bios,arch,source,common,loaded,words,resumed⟩ :=
    fullCompile_application_queued_prelude4_bios_events biosWorld profiles haltProfile waitProfile compiled pre application data nativeReserve covered platform quiet
  have ss : before.bus.machine.arch.segments .ss=0x7c0 := by
    rw [pre.stackSegment,(fullCompile_loaderCertificate compiled).addresses.dataSegment];rfl
  have frame : FullImageFirmwareMemoryFrame before.bus.machine.arch final.bus.machine.arch := by
    rw [arch];exact fullImage_application_prep4_keyboard_firmware_frame application.entry ss (by have := pre.room.lower;omega) pre.room.upper
  exact ⟨final,events,run,core,bios,arch,source,common,loaded,words,resumed,frame,frame.teletype stub,frame.keyboard_environment keyboard rfl⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_application_prep4_keyboard_firmware_frame
#print axioms SlispCompiler.Correctness.fullCompile_application_queued_prelude4_keyboard_bios_events
