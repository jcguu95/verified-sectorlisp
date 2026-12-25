import SlispCompiler.Correctness.FullImageRead86NativePatchEvents
import SlispCompiler.Correctness.FullImageConsCpuCertificates
import SlispCompiler.Correctness.FullImagePrintBootWordKeyboardFrame
import SlispCompiler.Correctness.FullImageTeletypeStubLoaded
import SlispCompiler.Correctness.FullImageExecutionControlFrame

/- Actual READ86 execution with no fixed DX role. Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

private theorem fullCompile_read86_patch_common_events_execution_resources {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State SectorLisp.X86.Memory}
    {limit reserve : Nat} {environment : InterruptLifecycle.Environment SectorLisp.X86.Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (entry : before.bus.machine.arch.ip = 86)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ target final event,
      lookupLabel image.labels 9 = .ok target ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 target ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageNativeJumpFrame before final := by
  obtain ⟨runtime,built,_,_⟩ := fullCompile_runtimeBuiltShape compiled
  obtain ⟨target,found⟩ := buildRuntime_lookup_of_patch_mem (offset := 86) (length := 4) (label := 9) built (by simp)
  obtain ⟨final,event,run,core,ip,queue,cursor,frame⟩ :=
    fullCompile_read86_native_patch_event_execution profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment found entry
      quiet.queue (quiet.cursor.trans entry) quiet.owner platform quiet.world quiet.running quiet.noReset quiet.previousReset
      quiet.boundary quiet.idle quiet.acknowledge quiet.decision quiet.unlocked quiet.noGrant quiet.noNmi quiet.noIntr quiet.noTrap
  have common := pre.native_jump_frame frame
  have resumed : FullImageGcRecursiveEventQuiet before final := {
    world := frame.world.trans frame.memory.symm,inputs := frame.inputs,queue := queue,cursor := cursor,
    owner := frame.owner.trans quiet.owner,running := frame.running,
    noReset := by rw [frame.inputs];exact quiet.noReset,previousReset := frame.reset.trans quiet.previousReset,
    boundary := frame.phase.trans quiet.boundary,idle := frame.idle.trans quiet.idle,acknowledge := frame.ack.trans quiet.acknowledge,
    unlocked := frame.unlocked,noNmi := frame.nmi.trans quiet.noNmi,noIntr := by rw [frame.inputs];exact quiet.noIntr,
    noTrap := (congrArg SectorLisp.X86.Flags.trap frame.flags).trans quiet.noTrap,noGrant := frame.grant,decision := frame.decision }
  exact ⟨target,final,event,found,run,core,common,ip,resumed,frame⟩

/-- The real selected compiler patch supplies the same one-step runtime CPU
and BIOS prefix while preserving current source resources and immutable data. -/

theorem fullCompile_read86_source_keyboard_patch_events
    (world : SectorLisp.X86.BiosWorld)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State SectorLisp.X86.Memory} {limit reserve : Nat}
    {keyboardCursor : SectorLisp.X86.Word} {environment : InterruptLifecycle.Environment SectorLisp.X86.Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text=.ok image)
    (pre : FullImageExecutionPre image semantic before.bus.machine.arch limit reserve)
    (stub : FullImageTeletypeStubLoaded before.bus.machine.arch)
    (keyboard : FullImageKeyboardEnvironment before.bus.machine.arch world keyboardCursor)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=86)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ target final events,
      lookupLabel image.labels 9=.ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      RuntimeCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      FullImageExecutionPre image semantic final.bus.machine.arch limit reserve ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 target ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageNativeJumpFrame before final ∧
      FullImageTeletypeStubLoaded final.bus.machine.arch ∧
      FullImageKeyboardEnvironment final.bus.machine.arch world keyboardCursor := by
  obtain ⟨target,final,event,found,run,core,common,ip,resumed,frame⟩ :=
    fullCompile_read86_patch_common_events_execution_resources profiles haltProfile waitProfile compiled pre entry platform quiet
  have selected := fullImageCons_selectedPatch_cpu (offset := 86) (length := 4) (label := 9)
    (fullCompile_runtimeBuiltShape compiled) (fullCompile_loaderCertificate compiled).runtimeUnique
    pre.runtimeWrites pre.codeSegment entry found (by decide) (by decide)
    (by intro runtime index built bound;exact buildRuntime_getTokenPatch_getElem? found built (by omega))
  have actual : ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch := .succ core (.zero _)
  have cpu := fullImageConsCpu_single_restrict selected actual
  have immutable : DataBytesLoaded image final.bus.machine.arch := by
    intro index byte member;rw [frame.memory];exact data index byte member
  exact ⟨target,final,_,found,.next run (.refl _),cpu,ArchitectureCore.base_steps_lift cpu,
    bios_execution_base_steps cpu world,common,immutable,ip,resumed,frame,
    stub.memory_frame frame.memory,keyboard.memory_frame frame.memory⟩


end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullCompile_read86_source_keyboard_patch_events
