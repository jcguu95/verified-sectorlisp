import SlispCompiler.Correctness.FullImageEvconSelectedPushParse
import SlispCompiler.Correctness.FullImageNativeEventReady
import SlispCompiler.Correctness.FullImageQuoteTailBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageEvconSelectedPushData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageFreshTwoConsumed before.bus.machine 402} before.bus.machine.arch.memory []
def fullImageEvconSelectedPushWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageEvconSelectedPushData before).bus
    (fullImageEvconSelectedPushWorld before.bus.machine.arch),fullImageEvconSelectedPushWorld before.bus.machine.arch⟩
def fullImageEvconSelectedPushBeats (st : ArchitecturalState) := fullImageEvconSelectedPushReads st ++ fullImageEvconSelectedPushWrites st
def fullImageEvconSelectedPushRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageEvconSelectedPushDecoded.instruction before.bus.machine
    (fullImageEvconSelectedPushWritten before) (fullImageEvconSelectedPushArch before.bus.machine.arch)
def fullImageEvconSelectedPushReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageEvconSelectedPushRetired profiles before) before.inputs

theorem fullImage_evcon_selected_push_returned_arch (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageEvconSelectedPushReturned profiles before).bus.machine.arch=fullImageEvconSelectedPushArch before.bus.machine.arch :=
  Retirement.finish_keeps_actual_arch fullImageEvconSelectedPushDecoded.instruction before.bus.machine
    {(fullImageEvconSelectedPushWritten before).bus.machine with arch:=fullImageEvconSelectedPushArch before.bus.machine.arch} .completed profiles.trapSampling

theorem fullCompile_evcon_selected_push_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=402) :
    SectorLisp.X86.RuntimeCore.Step st (fullImageEvconSelectedPushArch st) := by
  have window := fullCompile_evconSelected_originalWindow compiled runtime
  have byte0 : st.memory (SectorLisp.X86.physical (st.segments .cs) 402)=0xff := by rw [cs];exact window 0 (by decide)
  have byte1 : st.memory (SectorLisp.X86.physical (st.segments .cs) 403)=0x35 := by rw [cs];exact window 1 (by decide)
  have fetched : (SectorLisp.X86.fetch st).take 2=[255,53] := by
    unfold SectorLisp.X86.fetch
    rw [← List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    change [((st.memory (SectorLisp.X86.physical (st.segments .cs) 402)).toNat),((st.memory (SectorLisp.X86.physical (st.segments .cs) 403)).toNat)]=[255,53]
    rw [byte0,byte1];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([255,53]++(SectorLisp.X86.fetch st).drop 2)=
      some (.base (.base (.base (.core (.push (.memory ⟨some .di,none,0,.ds⟩))))),2) := rfl
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  unfold fullImageEvconSelectedPushArch fullImageEvconSelectedPushInstruction
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded];rfl⟩

/-- Fresh402 actual DS:DI read and SS:(SP−2) write andretirement shareoneevent/Core witness. -/
theorem fullCompile_evcon_selected_push_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform=OperandBus.ramPlatform) (entry : before.bus.machine.arch.ip=402) (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshTwoEvents true before.bus.machine 402)
        (fullImageGcReadEpochEvents (fullImageEvconSelectedPushBeats before.bus.machine.arch))
        (fullImageEvconSelectedPushBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageEvconSelectedPushReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageEvconSelectedPushReturned profiles before).bus.machine.arch := by
  let parsed := fullCompile_evcon_selected_push_parsed compiled runtime cs quiet.queue (quiet.cursor.trans entry) quiet.owner
  have grant : BusControl.grantDecision (fullImageEvconSelectedPushData before).bus before.inputs.hold=none := by
    simpa [fullImageEvconSelectedPushData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageFreshTwoConsumed,BusControl.grantDecision] using quiet.noGrant
  have history : EpochInput.Steps OperandBus.ramPlatform (fullImageEvconSelectedPushData before) before.inputs
      (fullImageGcReadEpochEvents (fullImageEvconSelectedPushBeats before.bus.machine.arch))
      (fullImageEvconSelectedPushBeats before.bus.machine.arch) (fullImageEvconSelectedPushWritten before) before.inputs := by
    simpa [fullImageEvconSelectedPushBeats,fullImageGcReadEpochEvents,fullImageEvconSelectedPushWritten,
      fullImageEvconSelectedPushData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshTwoConsumed] using
      fullImage_evcon_selected_push_epoch (before:=fullImageEvconSelectedPushData before) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageEvconSelectedPushBeats before.bus.machine.arch))
      (fullImageEvconSelectedPushBeats before.bus.machine.arch) (fullImageEvconSelectedPushRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImageEvconSelectedPushWritten before) (fullImageEvconSelectedPushArch before.bus.machine.arch) rfl history
      (fullImage_evcon_selected_push_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImageEvconSelectedPushReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageEvconSelectedPushRetired profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageEvconSelectedPushReturned profiles before).bus.machine.arch := by
    rw [fullImage_evcon_selected_push_returned_arch]
    exact SectorLisp.X86.ArchitectureCore.base_step_lift
      (fullCompile_evcon_selected_push_cpu compiled runtime cs entry)
  exact ⟨run,core⟩

end SlispCompiler.Correctness
