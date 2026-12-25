import SlispCompiler.Correctness.FullImageEvconSkipParse
import SlispCompiler.Correctness.FullImageNativeEventReady
import SlispCompiler.Correctness.FullImageQuoteTailBiosEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageEvconSkipData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine:=fullImageFreshTwoConsumed before.bus.machine 388} before.bus.machine.arch.memory []
def fullImageEvconSkipRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageEvconSkipDecoded.instruction before.bus.machine
    (fullImageEvconSkipData before) (fullImageEvconSkipArch before.bus.machine.arch)
def fullImageEvconSkipReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageEvconSkipRetired profiles before) before.inputs

theorem fullImage_evcon_skip_returned_arch (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageEvconSkipReturned profiles before).bus.machine.arch=fullImageEvconSkipArch before.bus.machine.arch :=
  Retirement.finish_keeps_actual_arch fullImageEvconSkipDecoded.instruction before.bus.machine
    {(fullImageEvconSkipData before).bus.machine with arch:=fullImageEvconSkipArch before.bus.machine.arch} .completed profiles.trapSampling

theorem fullCompile_evcon_skip_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=388) :
    SectorLisp.X86.RuntimeCore.Step st (fullImageEvconSkipArch st) := by
  have window := fullCompile_evconSkip_originalWindow compiled runtime
  have byte0 : st.memory (SectorLisp.X86.physical (st.segments .cs) 388)=0x8b := by rw [cs];exact window 0 (by decide)
  have byte1 : st.memory (SectorLisp.X86.physical (st.segments .cs) 389)=0x39 := by rw [cs];exact window 1 (by decide)
  have fetched : (SectorLisp.X86.fetch st).take 2=[139,57] := by
    unfold SectorLisp.X86.fetch
    rw [← List.map_take,show (List.range 6).take 2=[0,1] by decide]
    simp only [List.map_cons,List.map_nil]
    rw [entry]
    change [((st.memory (SectorLisp.X86.physical (st.segments .cs) 388)).toNat),((st.memory (SectorLisp.X86.physical (st.segments .cs) 389)).toNat)]=[139,57]
    rw [byte0,byte1];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode ([139,57]++(SectorLisp.X86.fetch st).drop 2)=
      some (.base (.base (.base (.core (.mov (.reg .di) (.memory ⟨some .bx,some .di,0,.ds⟩))))),2) := rfl
  rw [← fetched,List.take_append_drop] at decoded
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  rw [fullImageEvconSkipArch,fullImage_evcadr_mov_arch]
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded];rfl⟩

/-- Fresh388 actualDS:BX+DI CDR read andretirement shareoneevent/Core witness. -/
theorem fullCompile_evcon_skip_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs=BitVec.ofNat 16 image.executionSegment)
    (platform : environment.platform=OperandBus.ramPlatform) (entry : before.bus.machine.arch.ip=388) (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshTwoEvents true before.bus.machine 388)
        (fullImageGcReadEpochEvents (fullImageEvconSkipBeats before.bus.machine.arch))
        (fullImageEvconSkipBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageEvconSkipReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageEvconSkipReturned profiles before).bus.machine.arch := by
  let parsed := fullCompile_evcon_skip_parsed compiled runtime cs quiet.queue (quiet.cursor.trans entry) quiet.owner
  have grant : BusControl.grantDecision (fullImageEvconSkipData before).bus before.inputs.hold=none := by
    simpa [fullImageEvconSkipData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageFreshTwoConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before:=fullImageEvconSkipData before)
    (fullImageEvconSkipAddress before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageEvconSkipBeats before.bus.machine.arch))
      (fullImageEvconSkipBeats before.bus.machine.arch) (fullImageEvconSkipRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImageEvconSkipData before) (fullImageEvconSkipArch before.bus.machine.arch) rfl history
      (fullImage_evcadr_mov_action false profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events _ _ before.inputs)) (.ordinary (fullImageEvconSkipReturned profiles before)) :=
    RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _ (fullImageEvconSkipRetired profiles before)
      before.inputs operate quiet.boundary quiet.running quiet.decision epoch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageEvconSkipReturned profiles before).bus.machine.arch := by
    rw [fullImage_evcon_skip_returned_arch]
    exact SectorLisp.X86.ArchitectureCore.base_step_lift
      (fullCompile_evcon_skip_cpu compiled runtime cs entry)
  exact ⟨run,core⟩

end SlispCompiler.Correctness
