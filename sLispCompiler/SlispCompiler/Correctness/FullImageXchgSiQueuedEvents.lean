import SlispCompiler.Correctness.FullImageXchgSiFreshEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
/- Real queued AX/SI exchange. aided by Muse Spark and Codex. -/
def fullImageXchgSiQueuedConsumed (machine : Machine) : Machine :=
  Prefetch.consume machine [] .firstByte

def fullImage_xchg_si_queued_parsed (machine : Machine) (queued : machine.prefetch.bytes = [0x96]) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageXchgSiQueuedConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := [.consumed true 0x96]
  bytes := [0x96]
  decoded := fullImageXchgSiDecoded
  actualParse := rfl
  exhausted := rfl
  read := PrefetchBus.ReadBytes.consume true machine _ _ _ 0x96 [] [] [] queued
    (PrefetchBus.ReadBytes.done false _ _) }

def fullImageXchgSiQueuedData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageXchgSiQueuedConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageXchgSiQueuedRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageXchgSiDecoded.instruction before.bus.machine
    (fullImageXchgSiQueuedData before) (fullImageXchgSiArch before.bus.machine.arch)

def fullImageXchgSiQueuedReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageXchgSiQueuedRetired profiles before) before.inputs

/- Consume the actual NUL-prefetched XCHG96 without a synthetic refill. -/
theorem fullImage_xchg_si_queued_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (queued : before.bus.machine.prefetch.bytes = [0x96])
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction [.consumed true 0x96] [] [] before.inputs))
      (.ordinary (fullImageXchgSiQueuedReturned profiles before)) := by
  let parsed := fullImage_xchg_si_queued_parsed before.bus.machine queued
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events [] []
      (fullImageXchgSiQueuedRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs []
      parsed idle noAcknowledge none [] (fullImageXchgSiQueuedData before)
      (fullImageXchgSiArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl (fullImageXchgSiQueuedData before) before.inputs noReset)
      (fullImage_xchg_si_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events [] []
      (fullImageXchgSiQueuedRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_xchg_si_queued_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageXchgSiQueuedReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImageXchgSiQueuedReturned profiles before).bus.machine.prefetch.nextOffset = before.bus.machine.prefetch.nextOffset ∧
    (fullImageXchgSiQueuedReturned profiles before).bus.machine.arch.regs .ax = before.bus.machine.arch.regs .si ∧
    (fullImageXchgSiQueuedReturned profiles before).bus.machine.arch.regs .si = before.bus.machine.arch.regs .ax ∧
    (fullImageXchgSiQueuedReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageXchgSiQueuedReturned profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageXchgSiQueuedReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageXchgSiQueuedReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_xchg_si_queued_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageXchgSiQueuedReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageXchgSiQueuedReturned profiles before).bus.machine.mode = .running ∧
    (fullImageXchgSiQueuedReturned profiles before).previousReset = before.previousReset ∧
    (fullImageXchgSiQueuedReturned profiles before).phase = before.phase ∧
    (fullImageXchgSiQueuedReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageXchgSiQueuedReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageXchgSiQueuedReturned profiles before).bus.machine.locked = false ∧
    (fullImageXchgSiQueuedReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_xchg_si_queued_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageXchgSiQueuedReturned profiles before).bus.machine.arch.flags
      (fullImageXchgSiQueuedReturned profiles before).bus.machine.pending (fullImageXchgSiQueuedReturned profiles before).bus.machine.recognition
      (fullImageXchgSiQueuedReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageXchgSiQueuedReturned,InputControl.afterInstruction,fullImageXchgSiQueuedRetired,ExecutionPhases.retire,fullImageXchgSiQueuedData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageXchgSiQueuedConsumed,Prefetch.consume,fullImageXchgSiDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageXchgSiArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_xchg_si_queued_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageXchgSiQueuedReturned profiles before).bus (fullImageXchgSiQueuedReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageXchgSiQueuedReturned,InputControl.afterInstruction,fullImageXchgSiQueuedRetired,
    ExecutionPhases.retire,fullImageXchgSiQueuedData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageXchgSiQueuedConsumed,Prefetch.consume,
    fullImageXchgSiDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_xchg_si_queued_event_step
#print axioms SlispCompiler.Correctness.fullImage_xchg_si_queued_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_xchg_si_queued_returned_control
#print axioms SlispCompiler.Correctness.fullImage_xchg_si_queued_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_xchg_si_queued_returned_noGrant
