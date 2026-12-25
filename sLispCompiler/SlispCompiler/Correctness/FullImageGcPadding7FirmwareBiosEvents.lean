import SlispCompiler.Correctness.FullImageGcPaddingBiosEvents
import SlispCompiler.Correctness.FullImageGcPaddingPre
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- The actual seven-instruction440 padding reaches448 with unchanged RAM,
complete GC resources and firmware. DX need not be an environment word.
Aided by Muse Spark and Codex. -/
theorem fullCompile_gc_padding7_firmware_bios_events
    {text : String} {image : Image} {before : InputControl.State Memory}
    {semantic : AssemblyConcrete.RuntimeEvalState} {limit reserve : Nat}
    {environment : InterruptLifecycle.Environment Memory}
    (world : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text=.ok image)
    (pre : FullImageGcPaddingPre image semantic before.bus.machine.arch limit reserve)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch) (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=440) (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ final events,
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 7 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 7 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      final.bus.machine.arch.ip=448 ∧ FullImageGcPaddingPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧ FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      SectorLisp.X86.EvalGcPaddingFrame before.bus.machine.arch final.bus.machine.arch ∧
      (∀ offset : Word,SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨events,run,core,bios,arch,ip,resumed⟩ :=
    fullCompile_gc_padding7_bios_events world profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment entry platform quiet
  let final := fullImageGcPadding7Returned profiles before
  obtain ⟨representation,room,native,runtime,patched,frame⟩ :=
    fullImage_gc_padding7_resources profiles pre.representation pre.room pre.nativeCode pre.runtimeWrites pre.patchedRuntime arch
  have common : FullImageGcPaddingPre image semantic final.bus.machine.arch limit reserve :=
    ⟨representation,room,native,runtime,patched,(congrFun frame.segments .cs).trans pre.codeSegment,
      (congrFun frame.segments .ds).trans pre.dataSegment,(congrFun frame.segments .ss).trans pre.stackSegment,
      (congrFun frame.segments .es).trans pre.extraSegment,(frame.registers .bx (by decide)).trans pre.bx,frame.direction.trans pre.direction⟩
  have loaded : DataBytesLoaded image final.bus.machine.arch := by intro i byte found;rw [frame.memory];exact data i byte found
  have words (offset : Word) : SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
    unfold SectorLisp.X86.loadWord;rw [frame.memory,frame.segments]
  exact ⟨final,events,run,core,bios,ip,common,loaded,stub.memory_frame frame.memory,frame,words,resumed⟩
end SlispCompiler.Correctness
