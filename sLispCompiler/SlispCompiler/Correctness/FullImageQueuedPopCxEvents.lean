import SlispCompiler.Correctness.FullImageGcPopEventBridge
import SlispCompiler.Correctness.FullImageFreshPopCxEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000
def fullImageQueuedPopCxDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .pop (.reg .cx)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageQueuedPopCxConsumed (machine : Machine) : Machine :=
  Prefetch.consume machine [] .firstByte

def fullImage_queued_pop_cx_parsed (machine : Machine) (queued : machine.prefetch.bytes = [0x59]) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageQueuedPopCxConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := [.consumed true 0x59]
  bytes := [0x59]
  decoded := fullImageQueuedPopCxDecoded
  actualParse := rfl
  exhausted := rfl
  read := PrefetchBus.ReadBytes.consume true machine _ _ _ 0x59 [] [] [] queued
    (PrefetchBus.ReadBytes.done false _ _) }

def fullImageQueuedPopCxArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.pop .cx) 1 before

theorem fullImage_queued_pop_cx_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageQueuedPopCxDecoded.instruction
      before before.memory (fullImageGcStackReadBeats before) (fullImageQueuedPopCxArch before) before.memory := by
  let popped := StackBus.afterPop OperandBus.ramPlatform before before.memory
  let written := SectorLisp.X86.setReg popped .cx (fullImageGcStackWord before)
  have pop : StackBus.PopWord OperandBus.ramPlatform before before.memory (fullImageGcStackWord before)
      (fullImageGcStackReadBeats before) popped before.memory :=
    StackBus.PopWord.bus before before.memory before.memory (fullImageGcStackWord before)
    (fullImageGcStackReadBeats before) rfl (fullImageGcStack_readWord before)
  have data : StackBus.PopOperand OperandBus.ramPlatform none profiles.popSp before before.memory
      (.reg .cx) (fullImageGcStackReadBeats before)
      (StackBus.finishPopOperand profiles.popSp (.reg .cx) written) before.memory := by
    simpa only [List.append_nil] using
      (StackBus.PopOperand.apply (selected := none) (policy := profiles.popSp)
      before popped written before.memory before.memory before.memory
      (.reg .cx) (fullImageGcStackWord before) (fullImageGcStackReadBeats before) [] pop
      (OperandBus.Write.wordRegister .cx (fullImageGcStackWord before) before.memory))
  have finish : StackBus.finishPopOperand profiles.popSp (.reg .cx) written = written := by
    cases profiles.popSp <;> rfl
  rw [finish] at data
  exact ExecutionData.Action.pop _ _ _ _ _ _ data

def fullImageQueuedPopCxData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageQueuedPopCxConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageQueuedPopCxRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageQueuedPopCxDecoded.instruction before.bus.machine
    (fullImageQueuedPopCxData before) (fullImageQueuedPopCxArch before.bus.machine.arch)

def fullImageQueuedPopCxReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageQueuedPopCxRetired profiles before) before.inputs

/-- POP reads the actual SS:oldSP in one word cycle or two byte cycles.
Both source-authority POP-SP policies agree for the real CX destination. -/
theorem fullImage_queued_pop_cx_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (queued : before.bus.machine.prefetch.bytes = [0x59])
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
      (.ordinary (.instruction [.consumed true 0x59]
        (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
        (fullImageGcStackReadBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageQueuedPopCxReturned profiles before)) := by
  let parsed := fullImage_queued_pop_cx_parsed before.bus.machine queued
  have dataGrant : BusControl.grantDecision (fullImageQueuedPopCxData before).bus before.inputs.hold = none := by
    simpa [fullImageQueuedPopCxData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageQueuedPopCxConsumed,Prefetch.consume,BusControl.grantDecision] using noGrant
  have history := fullImageGcStack_read_epoch (before := fullImageQueuedPopCxData before)
    (inputs := before.inputs) rfl noReset owner idle dataGrant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
      (fullImageGcStackReadBeats before.bus.machine.arch)
      (fullImageQueuedPopCxRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageQueuedPopCxData before)
      (fullImageQueuedPopCxArch before.bus.machine.arch) rfl history
      (fullImage_queued_pop_cx_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageQueuedPopCxRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_queued_pop_cx_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageQueuedPopCxReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImageQueuedPopCxReturned profiles before).bus.machine.prefetch.nextOffset = before.bus.machine.prefetch.nextOffset ∧
    (fullImageQueuedPopCxReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp + 2 ∧
    (fullImageQueuedPopCxReturned profiles before).bus.machine.arch.regs .cx = fullImageGcStackWord before.bus.machine.arch ∧
    (fullImageQueuedPopCxReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageQueuedPopCxReturned profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageQueuedPopCxReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageQueuedPopCxReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_queued_pop_cx_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageQueuedPopCxReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageQueuedPopCxReturned profiles before).bus.machine.mode = .running ∧
    (fullImageQueuedPopCxReturned profiles before).previousReset = before.previousReset ∧
    (fullImageQueuedPopCxReturned profiles before).phase = before.phase ∧
    (fullImageQueuedPopCxReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageQueuedPopCxReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageQueuedPopCxReturned profiles before).bus.machine.locked = false ∧
    (fullImageQueuedPopCxReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_queued_pop_cx_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageQueuedPopCxReturned profiles before).bus.machine.arch.flags
      (fullImageQueuedPopCxReturned profiles before).bus.machine.pending (fullImageQueuedPopCxReturned profiles before).bus.machine.recognition
      (fullImageQueuedPopCxReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageQueuedPopCxReturned,InputControl.afterInstruction,fullImageQueuedPopCxRetired,ExecutionPhases.retire,fullImageQueuedPopCxData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageQueuedPopCxConsumed,Prefetch.consume,fullImageQueuedPopCxDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageQueuedPopCxArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_queued_pop_cx_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageQueuedPopCxReturned profiles before).bus (fullImageQueuedPopCxReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageQueuedPopCxReturned,InputControl.afterInstruction,fullImageQueuedPopCxRetired,
    ExecutionPhases.retire,fullImageQueuedPopCxData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageQueuedPopCxConsumed,Prefetch.consume,
    fullImageQueuedPopCxDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_queued_pop_cx_action
#print axioms SlispCompiler.Correctness.fullImage_queued_pop_cx_event_step
#print axioms SlispCompiler.Correctness.fullImage_queued_pop_cx_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_queued_pop_cx_returned_noGrant
