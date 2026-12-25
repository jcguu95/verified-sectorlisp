import SlispCompiler.Correctness.FullImageCarFreshParse

/- Actual CAR fresh fetch and existing memory action; no duplication of queued proof.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

/-- Real DS:DI value read follows the original385 opcode. the actual operand bus supplies RAM and retirement keeps it. -/
theorem fullCompile_car_fresh_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform=OperandBus.ramPlatform) (entry : before.bus.machine.arch.ip=385) (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshOddPairEvents before.bus.machine 385)
        (fullImageGcReadEpochEvents (fullImageEvCadrMovBeats true before.bus.machine.arch))
        (fullImageEvCadrMovBeats true before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageAssocValueReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageAssocValueReturned profiles before).bus.machine.arch := by
  let parsed := fullCompile_car_fresh_parsed compiled runtime cs quiet.queue (quiet.cursor.trans entry) quiet.owner
  have grant : BusControl.grantDecision (fullImageAssocValueData before).bus before.inputs.hold=none := by
    simpa [fullImageAssocValueData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageGcPairConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before:=fullImageAssocValueData before)
    (fullImageEvCadrMovAddress true before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageEvCadrMovBeats true before.bus.machine.arch))
      (fullImageEvCadrMovBeats true before.bus.machine.arch) (fullImageAssocValueRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImageAssocValueData before) (fullImageAssocValueArch before.bus.machine.arch) rfl history
      (fullImage_evcadr_mov_action true profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImageAssocValueReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageAssocValueRetired profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageAssocValueReturned profiles before).bus.machine.arch := by
    rw [fullImage_assoc_value_returned_arch]
    have same := fullImage_evcadr_mov_arch true before.bus.machine.arch
    rw [show fullImageAssocValueArch before.bus.machine.arch=SectorLisp.X86.FullCore.execute (SectorLisp.X86.assocSiteInstruction .value) 2 before.bus.machine.arch from same]
    exact fullCompile_assoc_site_core .value compiled runtime cs entry
  exact ⟨run,core⟩

end SlispCompiler.Correctness
