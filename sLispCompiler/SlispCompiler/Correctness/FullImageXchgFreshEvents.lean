import SlispCompiler.Correctness.FullImageFreshOpcodeRead
import SlispCompiler.Correctness.FullImageGcCallerXchgEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImage_xchg_fresh_parsed (machine : Machine) (fresh : machine.prefetch.bytes = [])
    (opcode : machine.arch.memory (fullImageRetCodeAddress machine) = 0x97) (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageRetFreshConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := fullImageFreshOpcodeEvents machine 0x97
  bytes := [0x97]
  decoded := fullImageGcCallerXchgDecoded
  actualParse := rfl
  exhausted := rfl
  read := fullImage_fresh_opcode_read machine 0x97 fresh opcode owner }

def fullImageXchgFreshData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageRetFreshConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageXchgFreshRetired (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageGcCallerXchgDecoded.instruction before.bus.machine
    (fullImageXchgFreshData before) (fullImageGcCallerXchgArch before.bus.machine.arch)

def fullImageXchgFreshReturned (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageXchgFreshRetired profiles before) before.inputs

theorem fullImage_xchg_fresh_event_step {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (fresh : before.bus.machine.prefetch.bytes = [])
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x97)
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageFreshOpcodeEvents before.bus.machine 0x97) [] [] before.inputs))
      (.ordinary (fullImageXchgFreshReturned profiles before)) := by
  let parsed := fullImage_xchg_fresh_parsed before.bus.machine fresh opcode owner
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageXchgFreshRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageXchgFreshData before) (fullImageGcCallerXchgArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (fullImageGc_caller_xchg_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageXchgFreshRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_xchg_fresh_returned_core (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (next : before.bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip)
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x97) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageXchgFreshReturned profiles before).bus.machine.arch := by
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip) = 0x97 := by
    simpa only [fullImageRetCodeAddress,next] using opcode
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch = 151 :: (SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat :: _ = _
    have zero : before.bus.machine.arch.ip+0 = before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,byte]; rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch) =
      some (.base (.base (.base (.core (.xchgReg .ax .di)))),1) := by rw [fetched]; rfl
  exact ⟨.base (.base (.base (.core (.xchgReg .ax .di)))),1,decoded,.base false (.base (.base (.core (.xchgReg .ax .di)))) 1 before.bus.machine.arch⟩

theorem fullImage_xchg_fresh_returned_frame (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageXchgFreshReturned profiles before).bus.machine.arch.regs .ax = before.bus.machine.arch.regs .di ∧
    (fullImageXchgFreshReturned profiles before).bus.machine.arch.regs .di = before.bus.machine.arch.regs .ax ∧
    (fullImageXchgFreshReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp ∧
    (fullImageXchgFreshReturned profiles before).bus.machine.arch.regs .cx = before.bus.machine.arch.regs .cx ∧
    (fullImageXchgFreshReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageXchgFreshReturned profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageXchgFreshReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageXchgFreshReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+1 ∧
    (fullImageXchgFreshReturned profiles before).bus.machine.prefetch = (fullImageRetFreshConsumed before.bus.machine).prefetch ∧
    (fullImageXchgFreshReturned profiles before).world = before.bus.machine.arch.memory ∧
    (fullImageXchgFreshReturned profiles before).inputs = before.inputs := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_xchg_fresh_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageXchgFreshReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageXchgFreshReturned profiles before).bus.machine.mode = .running ∧
    (fullImageXchgFreshReturned profiles before).previousReset = before.previousReset ∧
    (fullImageXchgFreshReturned profiles before).phase = before.phase ∧
    (fullImageXchgFreshReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageXchgFreshReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageXchgFreshReturned profiles before).bus.machine.locked = false ∧
    (fullImageXchgFreshReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_xchg_fresh_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageXchgFreshReturned profiles before).bus.machine.arch.flags
      (fullImageXchgFreshReturned profiles before).bus.machine.pending (fullImageXchgFreshReturned profiles before).bus.machine.recognition
      (fullImageXchgFreshReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageXchgFreshReturned,InputControl.afterInstruction,fullImageXchgFreshRetired,ExecutionPhases.retire,fullImageXchgFreshData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageRetFreshConsumed,fullImageGcCallerXchgDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageGcCallerXchgArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_xchg_fresh_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageXchgFreshReturned profiles before).bus (fullImageXchgFreshReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageXchgFreshReturned,InputControl.afterInstruction,fullImageXchgFreshRetired,
    ExecutionPhases.retire,fullImageXchgFreshData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageRetFreshConsumed,
    fullImageGcCallerXchgDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

end SlispCompiler.Correctness
