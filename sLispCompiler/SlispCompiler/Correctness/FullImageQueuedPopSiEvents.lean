import SlispCompiler.Correctness.FullImageGcPopEventBridge
import SlispCompiler.Correctness.FullImageFreshPopSiEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000
def fullImageQueuedPopSiDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .pop (.reg .si)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageQueuedPopSiConsumed (machine : Machine) : Machine :=
  Prefetch.consume machine [] .firstByte

def fullImage_queued_pop_si_parsed (machine : Machine) (queued : machine.prefetch.bytes = [0x5e]) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageQueuedPopSiConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := [.consumed true 0x5e]
  bytes := [0x5e]
  decoded := fullImageQueuedPopSiDecoded
  actualParse := rfl
  exhausted := rfl
  read := PrefetchBus.ReadBytes.consume true machine _ _ _ 0x5e [] [] [] queued
    (PrefetchBus.ReadBytes.done false _ _) }

def fullImageQueuedPopSiArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.pop .si) 1 before

theorem fullImage_queued_pop_si_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageQueuedPopSiDecoded.instruction
      before before.memory (fullImageGcStackReadBeats before) (fullImageQueuedPopSiArch before) before.memory := by
  let popped := StackBus.afterPop OperandBus.ramPlatform before before.memory
  let written := SectorLisp.X86.setReg popped .si (fullImageGcStackWord before)
  have pop : StackBus.PopWord OperandBus.ramPlatform before before.memory (fullImageGcStackWord before)
      (fullImageGcStackReadBeats before) popped before.memory :=
    StackBus.PopWord.bus before before.memory before.memory (fullImageGcStackWord before)
    (fullImageGcStackReadBeats before) rfl (fullImageGcStack_readWord before)
  have data : StackBus.PopOperand OperandBus.ramPlatform none profiles.popSp before before.memory
      (.reg .si) (fullImageGcStackReadBeats before)
      (StackBus.finishPopOperand profiles.popSp (.reg .si) written) before.memory := by
    simpa only [List.append_nil] using
      (StackBus.PopOperand.apply (selected := none) (policy := profiles.popSp)
      before popped written before.memory before.memory before.memory
      (.reg .si) (fullImageGcStackWord before) (fullImageGcStackReadBeats before) [] pop
      (OperandBus.Write.wordRegister .si (fullImageGcStackWord before) before.memory))
  have finish : StackBus.finishPopOperand profiles.popSp (.reg .si) written = written := by
    cases policy : profiles.popSp <;> simp [StackBus.finishPopOperand,policy]
  rw [finish] at data
  exact ExecutionData.Action.pop _ _ _ _ _ _ data

def fullImageQueuedPopSiData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageQueuedPopSiConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageQueuedPopSiRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageQueuedPopSiDecoded.instruction before.bus.machine
    (fullImageQueuedPopSiData before) (fullImageQueuedPopSiArch before.bus.machine.arch)

def fullImageQueuedPopSiReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageQueuedPopSiRetired profiles before) before.inputs

/-- POP reads the actual SS:oldSP in one word cycle or two byte cycles.
Both source-authority POP-SP policies agree for the real SI destination. -/
theorem fullImage_queued_pop_si_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (queued : before.bus.machine.prefetch.bytes = [0x5e])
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
      (.ordinary (.instruction [.consumed true 0x5e]
        (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
        (fullImageGcStackReadBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageQueuedPopSiReturned profiles before)) := by
  let parsed := fullImage_queued_pop_si_parsed before.bus.machine queued
  have dataGrant : BusControl.grantDecision (fullImageQueuedPopSiData before).bus before.inputs.hold = none := by
    simpa [fullImageQueuedPopSiData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageQueuedPopSiConsumed,Prefetch.consume,BusControl.grantDecision] using noGrant
  have history := fullImageGcStack_read_epoch (before := fullImageQueuedPopSiData before)
    (inputs := before.inputs) rfl noReset owner idle dataGrant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
      (fullImageGcStackReadBeats before.bus.machine.arch)
      (fullImageQueuedPopSiRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageQueuedPopSiData before)
      (fullImageQueuedPopSiArch before.bus.machine.arch) rfl history
      (fullImage_queued_pop_si_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageQueuedPopSiRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_queued_pop_si_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageQueuedPopSiReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImageQueuedPopSiReturned profiles before).bus.machine.prefetch.nextOffset = before.bus.machine.prefetch.nextOffset ∧
    (fullImageQueuedPopSiReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp + 2 ∧
    (fullImageQueuedPopSiReturned profiles before).bus.machine.arch.regs .si = fullImageGcStackWord before.bus.machine.arch ∧
    (fullImageQueuedPopSiReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageQueuedPopSiReturned profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageQueuedPopSiReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageQueuedPopSiReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_queued_pop_si_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageQueuedPopSiReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageQueuedPopSiReturned profiles before).bus.machine.mode = .running ∧
    (fullImageQueuedPopSiReturned profiles before).previousReset = before.previousReset ∧
    (fullImageQueuedPopSiReturned profiles before).phase = before.phase ∧
    (fullImageQueuedPopSiReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageQueuedPopSiReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageQueuedPopSiReturned profiles before).bus.machine.locked = false ∧
    (fullImageQueuedPopSiReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_queued_pop_si_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageQueuedPopSiReturned profiles before).bus.machine.arch.flags
      (fullImageQueuedPopSiReturned profiles before).bus.machine.pending (fullImageQueuedPopSiReturned profiles before).bus.machine.recognition
      (fullImageQueuedPopSiReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageQueuedPopSiReturned,InputControl.afterInstruction,fullImageQueuedPopSiRetired,ExecutionPhases.retire,fullImageQueuedPopSiData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageQueuedPopSiConsumed,Prefetch.consume,fullImageQueuedPopSiDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageQueuedPopSiArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_queued_pop_si_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageQueuedPopSiReturned profiles before).bus (fullImageQueuedPopSiReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageQueuedPopSiReturned,InputControl.afterInstruction,fullImageQueuedPopSiRetired,
    ExecutionPhases.retire,fullImageQueuedPopSiData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageQueuedPopSiConsumed,Prefetch.consume,
    fullImageQueuedPopSiDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

end SlispCompiler.Correctness
