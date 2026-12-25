import SlispCompiler.Correctness.FullImageGcPopEventBridge
import SlispCompiler.Correctness.FullImageFreshPopAxEvents
/- Actual queued POP AX for the compiled native application middle.
Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000
def fullImageQueuedPopAxDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .pop (.reg .ax)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageQueuedPopAxConsumed (machine : Machine) : Machine :=
  Prefetch.consume machine [] .firstByte

def fullImage_queued_pop_ax_parsed (machine : Machine) (queued : machine.prefetch.bytes = [0x58]) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageQueuedPopAxConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := [.consumed true 0x58]
  bytes := [0x58]
  decoded := fullImageQueuedPopAxDecoded
  actualParse := rfl
  exhausted := rfl
  read := PrefetchBus.ReadBytes.consume true machine _ _ _ 0x58 [] [] [] queued
    (PrefetchBus.ReadBytes.done false _ _) }

def fullImageQueuedPopAxArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.pop .ax) 1 before

theorem fullImage_queued_pop_ax_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageQueuedPopAxDecoded.instruction
      before before.memory (fullImageGcStackReadBeats before) (fullImageQueuedPopAxArch before) before.memory := by
  let popped := StackBus.afterPop OperandBus.ramPlatform before before.memory
  let written := SectorLisp.X86.setReg popped .ax (fullImageGcStackWord before)
  have pop : StackBus.PopWord OperandBus.ramPlatform before before.memory (fullImageGcStackWord before)
      (fullImageGcStackReadBeats before) popped before.memory :=
    StackBus.PopWord.bus before before.memory before.memory (fullImageGcStackWord before)
    (fullImageGcStackReadBeats before) rfl (fullImageGcStack_readWord before)
  have data : StackBus.PopOperand OperandBus.ramPlatform none profiles.popSp before before.memory
      (.reg .ax) (fullImageGcStackReadBeats before)
      (StackBus.finishPopOperand profiles.popSp (.reg .ax) written) before.memory := by
    simpa only [List.append_nil] using
      (StackBus.PopOperand.apply (selected := none) (policy := profiles.popSp)
      before popped written before.memory before.memory before.memory
      (.reg .ax) (fullImageGcStackWord before) (fullImageGcStackReadBeats before) [] pop
      (OperandBus.Write.wordRegister .ax (fullImageGcStackWord before) before.memory))
  have finish : StackBus.finishPopOperand profiles.popSp (.reg .ax) written = written := by
    cases policy : profiles.popSp <;> simp [StackBus.finishPopOperand,policy]
  rw [finish] at data
  exact ExecutionData.Action.pop _ _ _ _ _ _ data

def fullImageQueuedPopAxData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageQueuedPopAxConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageQueuedPopAxRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageQueuedPopAxDecoded.instruction before.bus.machine
    (fullImageQueuedPopAxData before) (fullImageQueuedPopAxArch before.bus.machine.arch)

def fullImageQueuedPopAxReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageQueuedPopAxRetired profiles before) before.inputs

/-- POP reads the actual SS:oldSP in one word cycle or two byte cycles.
Both source-authority POP-SP policies agree for the real AX destination. -/
theorem fullImage_queued_pop_ax_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (queued : before.bus.machine.prefetch.bytes = [0x58])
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
      (.ordinary (.instruction [.consumed true 0x58]
        (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
        (fullImageGcStackReadBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageQueuedPopAxReturned profiles before)) := by
  let parsed := fullImage_queued_pop_ax_parsed before.bus.machine queued
  have dataGrant : BusControl.grantDecision (fullImageQueuedPopAxData before).bus before.inputs.hold = none := by
    simpa [fullImageQueuedPopAxData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageQueuedPopAxConsumed,Prefetch.consume,BusControl.grantDecision] using noGrant
  have history := fullImageGcStack_read_epoch (before := fullImageQueuedPopAxData before)
    (inputs := before.inputs) rfl noReset owner idle dataGrant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
      (fullImageGcStackReadBeats before.bus.machine.arch)
      (fullImageQueuedPopAxRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageQueuedPopAxData before)
      (fullImageQueuedPopAxArch before.bus.machine.arch) rfl history
      (fullImage_queued_pop_ax_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageQueuedPopAxRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_queued_pop_ax_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageQueuedPopAxReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImageQueuedPopAxReturned profiles before).bus.machine.prefetch.nextOffset = before.bus.machine.prefetch.nextOffset ∧
    (fullImageQueuedPopAxReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp + 2 ∧
    (fullImageQueuedPopAxReturned profiles before).bus.machine.arch.regs .ax = fullImageGcStackWord before.bus.machine.arch ∧
    (fullImageQueuedPopAxReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageQueuedPopAxReturned profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageQueuedPopAxReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageQueuedPopAxReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_queued_pop_ax_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageQueuedPopAxReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageQueuedPopAxReturned profiles before).bus.machine.mode = .running ∧
    (fullImageQueuedPopAxReturned profiles before).previousReset = before.previousReset ∧
    (fullImageQueuedPopAxReturned profiles before).phase = before.phase ∧
    (fullImageQueuedPopAxReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageQueuedPopAxReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageQueuedPopAxReturned profiles before).bus.machine.locked = false ∧
    (fullImageQueuedPopAxReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_queued_pop_ax_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageQueuedPopAxReturned profiles before).bus.machine.arch.flags
      (fullImageQueuedPopAxReturned profiles before).bus.machine.pending (fullImageQueuedPopAxReturned profiles before).bus.machine.recognition
      (fullImageQueuedPopAxReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageQueuedPopAxReturned,InputControl.afterInstruction,fullImageQueuedPopAxRetired,ExecutionPhases.retire,fullImageQueuedPopAxData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageQueuedPopAxConsumed,Prefetch.consume,fullImageQueuedPopAxDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageQueuedPopAxArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_queued_pop_ax_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageQueuedPopAxReturned profiles before).bus (fullImageQueuedPopAxReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageQueuedPopAxReturned,InputControl.afterInstruction,fullImageQueuedPopAxRetired,
    ExecutionPhases.retire,fullImageQueuedPopAxData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageQueuedPopAxConsumed,Prefetch.consume,
    fullImageQueuedPopAxDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

end SlispCompiler.Correctness
