import SlispCompiler.Correctness.FullImagePrintCellPushParse
import SlispCompiler.Correctness.FullImageNativeEventReady
import SlispCompiler.Correctness.FullImageQuoteTailBiosEvents

/- Actual printer cell PUSH124; aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImagePrintCellPushData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageFreshTwoConsumed before.bus.machine 124} before.bus.machine.arch.memory []
def fullImagePrintCellPushWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImagePrintCellPushData before).bus
    (fullImagePrintCellPushWorld before.bus.machine.arch),fullImagePrintCellPushWorld before.bus.machine.arch⟩
def fullImagePrintCellPushBeats (st : ArchitecturalState) := fullImagePrintCellPushReads st ++ fullImagePrintCellPushWrites st
def fullImagePrintCellPushRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImagePrintCellPushDecoded.instruction before.bus.machine
    (fullImagePrintCellPushWritten before) (fullImagePrintCellPushArch before.bus.machine.arch)
def fullImagePrintCellPushReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImagePrintCellPushRetired profiles before) before.inputs

theorem fullImage_print_cell_push_returned_arch (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImagePrintCellPushReturned profiles before).bus.machine.arch=fullImagePrintCellPushArch before.bus.machine.arch :=
  Retirement.finish_keeps_actual_arch fullImagePrintCellPushDecoded.instruction before.bus.machine
    {(fullImagePrintCellPushWritten before).bus.machine with arch:=fullImagePrintCellPushArch before.bus.machine.arch} .completed profiles.trapSampling

theorem fullCompile_print_cell_push_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=124) :
    SectorLisp.X86.RuntimeCore.Step st (fullImagePrintCellPushArch st) := by
  have window := fullCompile_print_body_originalWindow (offset:=124) (length:=2) compiled runtime (Or.inl ⟨by decide,by decide⟩)
  have byte0 : st.memory (SectorLisp.X86.physical (st.segments .cs) 124)=0xff := by rw [cs];exact window 0 (by decide)
  have byte1 : st.memory (SectorLisp.X86.physical (st.segments .cs) 125)=0x30 := by rw [cs];exact window 1 (by decide)
  have fetched : (SectorLisp.X86.fetch st).take 2=[255,48] := by
    unfold SectorLisp.X86.fetch
    rw [← List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    change [((st.memory (SectorLisp.X86.physical (st.segments .cs) 124)).toNat),((st.memory (SectorLisp.X86.physical (st.segments .cs) 125)).toNat)]=[255,48]
    rw [byte0,byte1];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([255,48]++(SectorLisp.X86.fetch st).drop 2)=
      some (.base (.base (.base (.core (.push (.memory ⟨some .bx,some .si,0,.ds⟩))))),2) := rfl
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  unfold fullImagePrintCellPushArch fullImagePrintCellPushInstruction
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded];rfl⟩

/-- Fresh124 actual DS:[BX+SI] read and SS:(SP−2) write andretirement shareoneevent/Core witness. -/
theorem fullCompile_print_cell_push_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform=OperandBus.ramPlatform) (entry : before.bus.machine.arch.ip=124) (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshTwoEvents true before.bus.machine 124)
        (fullImageGcReadEpochEvents (fullImagePrintCellPushBeats before.bus.machine.arch))
        (fullImagePrintCellPushBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImagePrintCellPushReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImagePrintCellPushReturned profiles before).bus.machine.arch := by
  let parsed := fullCompile_print_cell_push_parsed compiled runtime cs quiet.queue (quiet.cursor.trans entry) quiet.owner
  have grant : BusControl.grantDecision (fullImagePrintCellPushData before).bus before.inputs.hold=none := by
    simpa [fullImagePrintCellPushData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageFreshTwoConsumed,BusControl.grantDecision] using quiet.noGrant
  have history : EpochInput.Steps OperandBus.ramPlatform (fullImagePrintCellPushData before) before.inputs
      (fullImageGcReadEpochEvents (fullImagePrintCellPushBeats before.bus.machine.arch))
      (fullImagePrintCellPushBeats before.bus.machine.arch) (fullImagePrintCellPushWritten before) before.inputs := by
    simpa [fullImagePrintCellPushBeats,fullImageGcReadEpochEvents,fullImagePrintCellPushWritten,
      fullImagePrintCellPushData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTwoConsumed] using
      fullImage_print_cell_push_epoch (before:=fullImagePrintCellPushData before) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImagePrintCellPushBeats before.bus.machine.arch))
      (fullImagePrintCellPushBeats before.bus.machine.arch) (fullImagePrintCellPushRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImagePrintCellPushWritten before) (fullImagePrintCellPushArch before.bus.machine.arch) rfl history
      (fullImage_print_cell_push_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImagePrintCellPushReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImagePrintCellPushRetired profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImagePrintCellPushReturned profiles before).bus.machine.arch := by
    rw [fullImage_print_cell_push_returned_arch]
    exact SectorLisp.X86.ArchitectureCore.base_step_lift
      (fullCompile_print_cell_push_cpu compiled runtime cs entry)
  exact ⟨run,core⟩

end SlispCompiler.Correctness
