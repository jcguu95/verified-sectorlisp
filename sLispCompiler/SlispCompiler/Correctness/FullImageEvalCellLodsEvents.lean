import SlispCompiler.Correctness.FullImagePairlisLodsResources
import SlispCompiler.Correctness.FullImageEvalCellHeaderCpu

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000

def fullCompile_eval_cell_lods_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = 416) (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageRetFreshConsumed machine) machine.arch.memory machine.arch.memory := {
  events := fullImageFreshOpcodeEvents machine 0xad
  bytes := [0xad],decoded := fullImagePairlisLodsDecoded
  actualParse := rfl,exhausted := rfl
  read := fullImage_fresh_opcode_read machine 0xad fresh (by
    have window := fullCompile_evalCellHeader_originalWindow compiled runtime
    have byte : machine.arch.memory (SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 416)=0xad := window 1 (by decide)
    simpa only [fullImageRetCodeAddress,next,cs] using byte) owner }

theorem fullCompile_eval_cell_lods_events {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 416)
    (platform : environment.platform = OperandBus.ramPlatform) (quiet : FullImageGcRecursiveEventQuiet before before) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshOpcodeEvents before.bus.machine 0xad)
        (fullImageGcReadEpochEvents (fullImagePairlisLodsBeats before.bus.machine.arch))
        (fullImagePairlisLodsBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImagePairlisLodsReturned profiles before)) ∧
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImagePairlisLodsReturned profiles before).bus.machine.arch ∧
    (fullImagePairlisLodsReturned profiles before).bus.machine.arch = SectorLisp.X86.pairlisArgument before.bus.machine.arch := by
  let parsed := fullCompile_eval_cell_lods_parsed compiled runtime cs quiet.queue (quiet.cursor.trans entry) quiet.owner
  have grant : BusControl.grantDecision (fullImagePairlisLodsData before).bus before.inputs.hold = none := by
    simpa [fullImagePairlisLodsData,ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageRetFreshConsumed,BusControl.grantDecision] using quiet.noGrant
  have history := fullImageRam_read_epoch (before := fullImagePairlisLodsData before)
    (fullImagePairlisLodsAddress before.bus.machine.arch) rfl quiet.noReset quiet.owner quiet.idle grant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImagePairlisLodsBeats before.bus.machine.arch))
      (fullImagePairlisLodsBeats before.bus.machine.arch) (fullImagePairlisLodsRetired profiles before) before.inputs := by
    rw [platform,quiet.world]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed quiet.idle quiet.acknowledge
      none _ (fullImagePairlisLodsData before) (fullImagePairlisLodsArch before.bus.machine.arch) rfl history
      (fullImage_pairlis_lods_action profiles before.bus.machine.arch)
  have operate : InputControl.CanOperate before := by refine ⟨quiet.noReset,quiet.previousReset,?_⟩;rw [quiet.running];decide
  have run : RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction parsed.events (fullImageGcReadEpochEvents (fullImagePairlisLodsBeats before.bus.machine.arch))
        (fullImagePairlisLodsBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImagePairlisLodsReturned profiles before)) := RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _ (fullImagePairlisLodsRetired profiles before) before.inputs
      operate quiet.boundary quiet.running quiet.decision epoch)
  have same := (fullImage_pairlis_lods_returned_arch profiles before).trans (fullImage_pairlis_lods_arch before.bus.machine.arch)
  have core : SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImagePairlisLodsReturned profiles before).bus.machine.arch := by
    rw [same];exact SectorLisp.X86.ArchitectureCore.base_step_lift (runtimeOriginalWindow_evalCellHeader_cpu
      (fullCompile_evalCellHeader_originalWindow compiled runtime) cs .operator (Or.inr (Or.inl rfl)) entry)
  exact ⟨run,core,same⟩

end SlispCompiler.Correctness
