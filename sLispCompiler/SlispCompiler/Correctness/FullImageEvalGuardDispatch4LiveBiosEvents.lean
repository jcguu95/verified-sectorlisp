import SlispCompiler.Correctness.FullImageEvalGuardDispatch4BiosEvents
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
theorem fullCompile_eval_guard_dispatch4_live_bios_events {text : String} {image : Image}
    {semantic : AssemblyConcrete.RuntimeEvalState} {before : InputControl.State Memory}
    {environment : InterruptLifecycle.Environment Memory} {limit reserve : Nat} {localEnvironment : Ptr}
    (biosWorld : SectorLisp.X86.BiosWorld) (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (pre : FullImageCallPre image semantic before.bus.machine.arch limit reserve localEnvironment)
    (entry : before.bus.machine.arch.ip=BitVec.ofNat 16 (image.entry+13))
    (boundary : FullImageStackBoundary before.bus.machine.arch) (nativeReserve : 15904≤reserve)
    (platform : environment.platform=OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    ∃ target, ∃ final : InputControl.State Memory, ∃ events,
      lookupLabel image.labels (Full.dispatchLabel (List.range image.initialHeap.size))=.ok target ∧
      RunControl.Steps environment profiles haltProfile waitProfile (.ordinary before) events (.ordinary final) ∧
      SectorLisp.X86.ArchitectureCore.Steps 4 before.bus.machine.arch final.bus.machine.arch ∧
      SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] ∧
      FullImageCallPre image semantic final.bus.machine.arch limit reserve localEnvironment ∧
      final.bus.machine.arch.ip=BitVec.ofNat 16 target ∧ final.bus.machine.arch.regs=before.bus.machine.arch.regs ∧
      final.bus.machine.arch.segments=before.bus.machine.arch.segments ∧ final.bus.machine.arch.memory=before.bus.machine.arch.memory ∧
      (∀ offset : Word, SectorLisp.X86.loadWord final.bus.machine.arch .ss offset=SectorLisp.X86.loadWord before.bus.machine.arch .ss offset) ∧
      FullImageGcRecursiveEventQuiet before final := by
  obtain ⟨middle,guardEvents,guardRun,guardCore,guardBios,guardCommon,guardIp,guardRegs,guardSegments,guardMemory,guardWords,guardQuiet⟩ :=
    fullCompile_eval_guard3_live_bios_events biosWorld profiles haltProfile waitProfile compiled pre boundary nativeReserve (fullCompile_label4 compiled) entry platform quiet
  have middleIp : middle.bus.machine.arch.ip=BitVec.ofNat 16 (image.entry+25) := by simpa only [Nat.add_assoc] using guardIp
  obtain ⟨target,found,bytes⟩ := fullCompile_dispatchJump compiled
  obtain ⟨final,jumpEvent,jumpRun,jumpCore,jumpIp,jumpQueue,jumpCursor,frame⟩ :=
    fullCompile_eval_dispatch_event_execution profiles haltProfile waitProfile compiled guardCommon.nativeCode guardCommon.codeSegment found middleIp
      guardQuiet.queue (guardQuiet.cursor.trans middleIp) guardQuiet.owner platform guardQuiet.world guardQuiet.running guardQuiet.noReset
      guardQuiet.previousReset guardQuiet.boundary guardQuiet.idle guardQuiet.acknowledge guardQuiet.decision guardQuiet.unlocked guardQuiet.noGrant
      guardQuiet.noNmi guardQuiet.noIntr guardQuiet.noTrap
  have jumpCpu := fullCompile_eval_dispatch_returned_cpu profiles middle compiled guardCommon.nativeCode guardCommon.codeSegment found middleIp
  have jumpBios := SectorLisp.X86.BiosExecution.cpu (fullImage_native_cpu_step_restrict jumpCpu jumpCore) (.zero _ biosWorld)
  have bios : SectorLisp.X86.BiosExecution 4 before.bus.machine.arch final.bus.machine.arch biosWorld biosWorld [] := by
    simpa using SectorLisp.X86.bios_execution_append guardBios jumpBios
  have common := guardCommon.native_jump_frame frame
  have resumed : FullImageGcRecursiveEventQuiet before final := {
    world := frame.world.trans frame.memory.symm,inputs := frame.inputs.trans guardQuiet.inputs,queue := jumpQueue,cursor := jumpCursor,
    owner := frame.owner.trans guardQuiet.owner,running := frame.running,noReset := by rw [frame.inputs];exact guardQuiet.noReset,
    previousReset := frame.reset.trans guardQuiet.previousReset,boundary := frame.phase.trans guardQuiet.boundary,
    idle := frame.idle.trans guardQuiet.idle,acknowledge := frame.ack.trans guardQuiet.acknowledge,unlocked := frame.unlocked,
    noNmi := frame.nmi.trans guardQuiet.noNmi,noIntr := by rw [frame.inputs];exact guardQuiet.noIntr,
    noTrap := (congrArg SectorLisp.X86.Flags.trap frame.flags).trans guardQuiet.noTrap,noGrant := frame.grant,decision := frame.decision }
  exact ⟨target,final,_,found,RunControl.steps_trans guardRun (.next jumpRun (.refl _)),
    fullImageGcArchitectureCore_steps_trans guardCore (.succ jumpCore (.zero _)),bios,common,jumpIp,frame.regs.trans guardRegs,
    frame.segments.trans guardSegments,frame.memory.trans guardMemory,fun offset => (frame.stackWord offset).trans (guardWords offset),resumed⟩

end SlispCompiler.Correctness
