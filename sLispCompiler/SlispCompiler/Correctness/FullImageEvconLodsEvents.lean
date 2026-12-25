import SlispCompiler.Correctness.FullImageEvconMovBiosEvents
import SlispCompiler.Correctness.FullImagePairlisLodsResources

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullImageEvconLodsConsumed (machine : Machine) : Machine := Prefetch.consume machine [] .firstByte

def fullImage_evcon_lods_parsed (machine : Machine) (queue : machine.prefetch.bytes=[0xad]) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageEvconLodsConsumed machine) machine.arch.memory machine.arch.memory := {
  events := [.consumed true 0xad]
  bytes := [0xad]
  decoded := fullImagePairlisLodsDecoded
  actualParse := rfl
  exhausted := rfl
  read := PrefetchBus.ReadBytes.consume true _ _ _ _ _ [] [] [] queue (PrefetchBus.ReadBytes.done false _ _) }

def fullImageEvconLodsData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin {before.bus with machine := fullImageEvconLodsConsumed before.bus.machine} before.bus.machine.arch.memory []
def fullImageEvconLodsRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImagePairlisLodsDecoded.instruction before.bus.machine (fullImageEvconLodsData before) (fullImagePairlisLodsArch before.bus.machine.arch)
def fullImageEvconLodsReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageEvconLodsRetired profiles before) before.inputs

theorem fullImage_evcon_lods_returned_arch (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageEvconLodsReturned profiles before).bus.machine.arch=fullImagePairlisLodsArch before.bus.machine.arch :=
  Retirement.finish_keeps_actual_arch fullImagePairlisLodsDecoded.instruction before.bus.machine
    {(fullImageEvconLodsData before).bus.machine with arch := fullImagePairlisLodsArch before.bus.machine.arch} .completed profiles.trapSampling

theorem fullCompile_evcon_lods_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=393) :
    SectorLisp.X86.RuntimeCore.Step st (SectorLisp.X86.pairlisArgument st) := by
  have window := fullCompile_evconPrelude_originalWindow compiled runtime
  have byte : st.memory (SectorLisp.X86.physical (st.segments .cs) st.ip)=0xad := by rw [entry,cs];exact window 3 (by decide)
  have fetched : SectorLisp.X86.fetch st=173::(SectorLisp.X86.fetch st).drop 1 := by
    change (st.memory (SectorLisp.X86.physical (st.segments .cs) (st.ip+0))).toNat::_=_
    have zero : st.ip+0=st.ip := BitVec.add_zero _
    rw [zero,byte];rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch st)=some (.base (.base (.base .lodsw)),1) := by rw [fetched];rfl
  have cpuDecoded := fullImage_native_base_decode_cpu decoded
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,cpuDecoded];rfl⟩

theorem fullCompile_evcon_lods_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 393)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImagePairlisQueuedQuiet before before 0xad 393 394) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction ([.consumed true 0xad])
        (fullImageGcReadEpochEvents (fullImagePairlisLodsBeats before.bus.machine.arch))
        (fullImagePairlisLodsBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageEvconLodsReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageEvconLodsReturned profiles before).bus.machine.arch ∧
    (fullImageEvconLodsReturned profiles before).bus.machine.arch = SectorLisp.X86.pairlisArgument before.bus.machine.arch := by
  let parsed := fullImage_evcon_lods_parsed before.bus.machine quiet.queue
  have grant : BusControl.grantDecision (fullImageEvconLodsData before).bus before.inputs.hold = none := by
    simpa [fullImageEvconLodsData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageEvconLodsConsumed,Prefetch.consume,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before := fullImageEvconLodsData before)
    (fullImagePairlisLodsAddress before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImagePairlisLodsBeats before.bus.machine.arch))
      (fullImagePairlisLodsBeats before.bus.machine.arch) (fullImageEvconLodsRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImageEvconLodsData before) (fullImagePairlisLodsArch before.bus.machine.arch) rfl history
      (fullImage_pairlis_lods_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events (fullImageGcReadEpochEvents (fullImagePairlisLodsBeats before.bus.machine.arch))
        (fullImagePairlisLodsBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageEvconLodsReturned profiles before)) := RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _ (fullImageEvconLodsRetired profiles before) before.inputs
      operate quiet.boundary quiet.running quiet.decision epoch)
  have same := (fullImage_evcon_lods_returned_arch profiles before).trans (fullImage_pairlis_lods_arch before.bus.machine.arch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageEvconLodsReturned profiles before).bus.machine.arch := by
    rw [same];exact SectorLisp.X86.ArchitectureCore.base_step_lift (fullCompile_evcon_lods_cpu compiled runtime cs entry)
  exact ⟨run,core,same⟩

end SlispCompiler.Correctness
