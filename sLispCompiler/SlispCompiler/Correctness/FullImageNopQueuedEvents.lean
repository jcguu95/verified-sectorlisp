import SlispCompiler.Correctness.FullImageGcCallerMovEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageNopQueuedDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .xchg .word (.reg .ax) (.reg .ax)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageNopQueuedConsumed (machine : Machine) : Machine :=
  Prefetch.consume machine [] .firstByte

def fullImage_nop_queued_parsed (machine : Machine) (queued : machine.prefetch.bytes = [0x90]) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageNopQueuedConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := [.consumed true 0x90]
  bytes := [0x90]
  decoded := fullImageNopQueuedDecoded
  actualParse := rfl
  exhausted := rfl
  read := PrefetchBus.ReadBytes.consume true machine _ _ _ 0x90 [] [] [] queued
    (PrefetchBus.ReadBytes.done false _ _) }

def fullImageNopQueuedArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.xchgReg .ax .ax) 1 before

/-- NOP is the actual XCHG AX,AX register action. -/
theorem fullImage_nop_queued_action (profiles : ExecutionData.Profiles)
    (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1
      fullImageNopQueuedDecoded.instruction before before.memory []
      (fullImageNopQueuedArch before) before.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.xchg .word before (.reg .ax) (.reg .ax)
      (before.regs .ax) (before.regs .ax) before.memory before.memory before.memory
      before.memory before.memory [] [] [] []
      (SectorLisp.X86.setReg before .ax (before.regs .ax))
      (SectorLisp.X86.setReg (SectorLisp.X86.setReg before .ax (before.regs .ax)) .ax (before.regs .ax))
      trivial (OperandBus.Read.wordRegister .ax before.memory)
      (OperandBus.Read.wordRegister .ax before.memory)
      (OperandBus.Write.wordRegister .ax (before.regs .ax) before.memory)
      (OperandBus.Write.wordRegister .ax (before.regs .ax) before.memory))

def fullImageNopQueuedData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageNopQueuedConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageNopQueuedRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageNopQueuedDecoded.instruction before.bus.machine
    (fullImageNopQueuedData before) (fullImageNopQueuedArch before.bus.machine.arch)

def fullImageNopQueuedReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageNopQueuedRetired profiles before) before.inputs

/-- Consume the NOP byte retained by the preceding aligned RAM fetch. -/
theorem fullImage_nop_queued_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (queued : before.bus.machine.prefetch.bytes = [0x90])
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction [.consumed true 0x90] [] [] before.inputs))
      (.ordinary (fullImageNopQueuedReturned profiles before)) := by
  let parsed := fullImage_nop_queued_parsed before.bus.machine queued
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events [] []
      (fullImageNopQueuedRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs []
      parsed idle noAcknowledge none [] (fullImageNopQueuedData before)
      (fullImageNopQueuedArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl (fullImageNopQueuedData before) before.inputs noReset)
      (fullImage_nop_queued_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events [] []
      (fullImageNopQueuedRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_nop_queued_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageNopQueuedReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImageNopQueuedReturned profiles before).bus.machine.prefetch.nextOffset = before.bus.machine.prefetch.nextOffset ∧
    (fullImageNopQueuedReturned profiles before).bus.machine.arch.regs .ax = before.bus.machine.arch.regs .ax ∧
    (fullImageNopQueuedReturned profiles before).bus.machine.arch.regs .ax = before.bus.machine.arch.regs .ax ∧
    (fullImageNopQueuedReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageNopQueuedReturned profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageNopQueuedReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageNopQueuedReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_nop_queued_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageNopQueuedReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageNopQueuedReturned profiles before).bus.machine.mode = .running ∧
    (fullImageNopQueuedReturned profiles before).previousReset = before.previousReset ∧
    (fullImageNopQueuedReturned profiles before).phase = before.phase ∧
    (fullImageNopQueuedReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageNopQueuedReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageNopQueuedReturned profiles before).bus.machine.locked = false ∧
    (fullImageNopQueuedReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_nop_queued_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageNopQueuedReturned profiles before).bus.machine.arch.flags
      (fullImageNopQueuedReturned profiles before).bus.machine.pending (fullImageNopQueuedReturned profiles before).bus.machine.recognition
      (fullImageNopQueuedReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageNopQueuedReturned,InputControl.afterInstruction,fullImageNopQueuedRetired,ExecutionPhases.retire,fullImageNopQueuedData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageNopQueuedConsumed,Prefetch.consume,fullImageNopQueuedDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageNopQueuedArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_nop_queued_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageNopQueuedReturned profiles before).bus (fullImageNopQueuedReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageNopQueuedReturned,InputControl.afterInstruction,fullImageNopQueuedRetired,
    ExecutionPhases.retire,fullImageNopQueuedData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageNopQueuedConsumed,Prefetch.consume,
    fullImageNopQueuedDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant


end SlispCompiler.Correctness
