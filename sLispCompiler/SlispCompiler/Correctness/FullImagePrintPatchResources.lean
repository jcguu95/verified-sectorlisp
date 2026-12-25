import SlispCompiler.Correctness.FullImagePrintNativePatchEvents
import SlispCompiler.Correctness.FullImageConsPatchResources
import SlispCompiler.Correctness.FullImageConsCpuCertificates

/- Current PRINT patch resources and compiler-derived label10 existence.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.X86 SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/-- Successful compilation resolves native label10; actual JMP170 constructs
that fresh native guard entry with all original source/caller resources. -/
theorem fullCompile_print_patch_common_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State SectorLisp.X86.Memory}
    {limit reserve : Nat} {localEnvironment : Ptr} {environment : InterruptLifecycle.Environment SectorLisp.X86.Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip = 170)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ target final event,
      lookupLabel image.labels 10 = .ok target ∧
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary final) ∧
      ArchitectureCore.Step before.bus.machine.arch final.bus.machine.arch ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.ip = BitVec.ofNat 16 target ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageNativeJumpFrame before final := by
  obtain ⟨runtime,built,_,_⟩ := fullCompile_runtimeBuiltShape compiled
  obtain ⟨target,found⟩ := buildRuntime_lookup_of_patch_mem (offset := 170) (length := 4) (label := 10) built (by simp)
  obtain ⟨final,event,run,core,ip,queue,cursor,frame⟩ :=
    fullCompile_print_native_patch_event_execution profiles haltProfile waitProfile compiled pre.runtimeWrites pre.codeSegment found entry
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
theorem fullCompile_print_patch_common_cpu_events
    (world : SectorLisp.X86.BiosWorld)
    {text : String} {image : Image} {semantic : AssemblyConcrete.RuntimeEvalState}
    {before : InputControl.State SectorLisp.X86.Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    {environment : InterruptLifecycle.Environment SectorLisp.X86.Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile) (compiled : Full.compile text=.ok image)
    (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (entry : before.bus.machine.arch.ip=170)
    (platform : environment.platform=OperandBus.ramPlatform)
    (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ target final events,
      lookupLabel image.labels 10=.ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      RuntimeCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 1 before.bus.machine.arch final.bus.machine.arch world world [] ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      DataBytesLoaded image final.bus.machine.arch ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 target ∧
      FullImageGcRecursiveEventQuiet before final ∧ FullImageNativeJumpFrame before final := by
  obtain ⟨target,final,event,found,run,core,common,ip,resumed,frame⟩ :=
    fullCompile_print_patch_common_events profiles haltProfile waitProfile compiled pre entry platform quiet
  have selected := fullImageCons_selectedPatch_cpu (offset := 170) (length := 4) (label := 10)
    (fullCompile_runtimeBuiltShape compiled) (fullCompile_loaderCertificate compiled).runtimeUnique
    pre.runtimeWrites pre.codeSegment entry found (by decide) (by decide)
    (by intro runtime index built bound;exact buildRuntime_printPatch_getElem? found built (by omega))
  have actual : ArchitectureCore.Steps 1 before.bus.machine.arch final.bus.machine.arch := .succ core (.zero _)
  have cpu := fullImageConsCpu_single_restrict selected actual
  have immutable : DataBytesLoaded image final.bus.machine.arch := by
    intro index byte member;rw [frame.memory];exact data index byte member
  exact ⟨target,final,_,found,.next run (.refl _),cpu,ArchitectureCore.base_steps_lift cpu,
    bios_execution_base_steps cpu world,common,immutable,ip,resumed,frame⟩

end SlispCompiler.Correctness
