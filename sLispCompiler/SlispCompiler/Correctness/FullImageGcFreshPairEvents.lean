import SlispCompiler.Correctness.FullImageGcFreshPairParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

namespace FullImageGcFreshPairKind
def beats (kind : FullImageGcFreshPairKind) (st : ArchitecturalState) : List BusAccess.Beat :=
  match kind with
  | .push => fullImageGcFreshPushReads st ++ fullImageGcFreshPushWrites st
  | .mov => fullImageGcFreshMovBeats st
def world (kind : FullImageGcFreshPairKind) (st : ArchitecturalState) : Memory :=
  match kind with | .push => fullImageGcFreshPushWorld st | .mov => st.memory
end FullImageGcFreshPairKind

def fullImageGcFreshPairData (kind : FullImageGcFreshPairKind)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageFreshTwoConsumed before.bus.machine (BitVec.ofNat 16 kind.offset) }
    before.bus.machine.arch.memory []

def fullImageGcFreshPairWritten (kind : FullImageGcFreshPairKind)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageGcFreshPairData kind before).bus
    (kind.world before.bus.machine.arch),kind.world before.bus.machine.arch⟩

def fullImageGcFreshPairRetired (kind : FullImageGcFreshPairKind)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles kind.instruction before.bus.machine
    (fullImageGcFreshPairWritten kind before) (kind.arch before.bus.machine.arch)

def fullImageGcFreshPairReturned (kind : FullImageGcFreshPairKind)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageGcFreshPairRetired kind profiles before) before.inputs

/-- Successful compiler bytes, actual frozen-operand RAM cycles, and real
retirement construct one ordinary instruction event without a history premise. -/
theorem fullCompile_gc_fresh_pair_event_step {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (kind : FullImageGcFreshPairKind) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : before.bus.machine.prefetch.bytes = [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 kind.offset)
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction
        (fullImageFreshTwoEvents true before.bus.machine (BitVec.ofNat 16 kind.offset))
        (fullImageGcReadEpochEvents (kind.beats before.bus.machine.arch))
        (kind.beats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageGcFreshPairReturned kind profiles before)) := by
  let parsed := fullCompile_gc_fresh_pair_parsed kind compiled runtime cs fresh next owner
  have dataGrant : BusControl.grantDecision (fullImageGcFreshPairData kind before).bus
      before.inputs.hold = none := by
    simpa [fullImageGcFreshPairData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageFreshTwoConsumed,BusControl.grantDecision] using noGrant
  have history : EpochInput.Steps OperandBus.ramPlatform
      (fullImageGcFreshPairData kind before) before.inputs
      (fullImageGcReadEpochEvents (kind.beats before.bus.machine.arch))
      (kind.beats before.bus.machine.arch)
      (fullImageGcFreshPairWritten kind before) before.inputs := by
    cases kind with
    | push =>
        simpa [FullImageGcFreshPairKind.beats,FullImageGcFreshPairKind.world,
          fullImageGcReadEpochEvents,fullImageGcFreshPairWritten,
          fullImageGcFreshPairData,ExecutionPhases.begin,ExecutionData.beginInstruction,
          fullImageFreshTwoConsumed] using
          (fullImageGc_fresh_push_epoch (before := fullImageGcFreshPairData .push before)
            rfl noReset owner idle dataGrant rfl)
    | mov =>
        have same : fullImageGcFreshPairWritten .mov before = fullImageGcFreshPairData .mov before := rfl
        rw [same]
        exact fullImageGc_fresh_mov_epoch rfl noReset owner idle dataGrant rfl
  have action : ExecutionData.Action OperandBus.ramPlatform profiles none 2 kind.instruction
      before.bus.machine.arch before.bus.machine.arch.memory
      (kind.beats before.bus.machine.arch) (kind.arch before.bus.machine.arch)
      (kind.world before.bus.machine.arch) := by
    cases kind with
    | push => exact fullImageGc_fresh_push_action profiles _
    | mov => exact fullImageGc_fresh_mov_action profiles _
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (kind.beats before.bus.machine.arch))
      (kind.beats before.bus.machine.arch)
      (fullImageGcFreshPairRetired kind profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageGcFreshPairWritten kind before)
      (kind.arch before.bus.machine.arch) rfl history action
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageGcFreshPairRetired kind profiles before) before.inputs canOperate boundary running decision epoch)

end SlispCompiler.Correctness
