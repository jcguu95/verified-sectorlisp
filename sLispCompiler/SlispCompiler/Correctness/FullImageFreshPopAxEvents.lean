import SlispCompiler.Correctness.FullImageFreshOpcodeRead
import SlispCompiler.Correctness.FullImageGcPopEventBridge

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageFreshPopAxDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .pop (.reg .ax)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageFreshPopAxConsumed (machine : Machine) : Machine :=
  fullImageRetFreshConsumed machine

def fullImage_fresh_pop_ax_parsed (machine : Machine)
    (fresh : machine.prefetch.bytes = [])
    (opcode : machine.arch.memory (fullImageRetCodeAddress machine) = 0x58)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageFreshPopAxConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := fullImageFreshOpcodeEvents machine 0x58
  bytes := [0x58]
  decoded := fullImageFreshPopAxDecoded
  actualParse := rfl
  exhausted := rfl
  read := fullImage_fresh_opcode_read machine 0x58 fresh opcode owner }

def fullImageFreshPopAxArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.pop .ax) 1 before

theorem fullImage_fresh_pop_ax_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageFreshPopAxDecoded.instruction
      before before.memory (fullImageGcStackReadBeats before) (fullImageFreshPopAxArch before) before.memory := by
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
    cases policy : profiles.popSp <;> simp [StackBus.finishPopOperand]
  rw [finish] at data
  exact ExecutionData.Action.pop _ _ _ _ _ _ data

def fullImageFreshPopAxData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageFreshPopAxConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageFreshPopAxRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageFreshPopAxDecoded.instruction before.bus.machine
    (fullImageFreshPopAxData before) (fullImageFreshPopAxArch before.bus.machine.arch)

def fullImageFreshPopAxReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageFreshPopAxRetired profiles before) before.inputs

/-- POP reads the actual SS:oldSP in one word cycle or two byte cycles.
Both source-authority POP-SP policies agree for the real AX destination. -/
theorem fullImage_fresh_pop_ax_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (fresh : before.bus.machine.prefetch.bytes = [])
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x58)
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
      (.ordinary (.instruction (fullImageFreshOpcodeEvents before.bus.machine 0x58)
        (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
        (fullImageGcStackReadBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageFreshPopAxReturned profiles before)) := by
  let parsed := fullImage_fresh_pop_ax_parsed before.bus.machine fresh opcode owner
  have dataGrant : BusControl.grantDecision (fullImageFreshPopAxData before).bus before.inputs.hold = none := by
    simpa [fullImageFreshPopAxData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageFreshPopAxConsumed,fullImageRetFreshConsumed,Prefetch.consume,BusControl.grantDecision] using noGrant
  have history := fullImageGcStack_read_epoch (before := fullImageFreshPopAxData before)
    (inputs := before.inputs) rfl noReset owner idle dataGrant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
      (fullImageGcStackReadBeats before.bus.machine.arch)
      (fullImageFreshPopAxRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageFreshPopAxData before)
      (fullImageFreshPopAxArch before.bus.machine.arch) rfl history
      (fullImage_fresh_pop_ax_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageFreshPopAxRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_fresh_pop_ax_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageFreshPopAxReturned profiles before).bus.machine.prefetch.bytes = (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes ∧
    (fullImageFreshPopAxReturned profiles before).bus.machine.prefetch.nextOffset = (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset ∧
    (fullImageFreshPopAxReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp + 2 ∧
    (fullImageFreshPopAxReturned profiles before).bus.machine.arch.regs .ax = fullImageGcStackWord before.bus.machine.arch ∧
    (fullImageFreshPopAxReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageFreshPopAxReturned profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageFreshPopAxReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageFreshPopAxReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_fresh_pop_ax_returned_core (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (next : before.bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip)
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x58) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageFreshPopAxReturned profiles before).bus.machine.arch := by
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip) = 0x58 := by
    simpa only [fullImageRetCodeAddress,next] using opcode
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch = 88 :: (SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat :: _ = _
    have zero : before.bus.machine.arch.ip+0 = before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,byte]; rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch) =
      some (.base (.base (.base (.core (.pop .ax)))),1) := by rw [fetched]; rfl
  exact ⟨.base (.base (.base (.core (.pop .ax)))),1,decoded,.base false (.base (.base (.core (.pop .ax)))) 1 before.bus.machine.arch⟩
theorem fullImage_fresh_pop_ax_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageFreshPopAxReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageFreshPopAxReturned profiles before).bus.machine.mode = .running ∧
    (fullImageFreshPopAxReturned profiles before).previousReset = before.previousReset ∧
    (fullImageFreshPopAxReturned profiles before).phase = before.phase ∧
    (fullImageFreshPopAxReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageFreshPopAxReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageFreshPopAxReturned profiles before).bus.machine.locked = false ∧
    (fullImageFreshPopAxReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_fresh_pop_ax_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageFreshPopAxReturned profiles before).bus.machine.arch.flags
      (fullImageFreshPopAxReturned profiles before).bus.machine.pending (fullImageFreshPopAxReturned profiles before).bus.machine.recognition
      (fullImageFreshPopAxReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageFreshPopAxReturned,InputControl.afterInstruction,fullImageFreshPopAxRetired,ExecutionPhases.retire,fullImageFreshPopAxData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshPopAxConsumed,fullImageRetFreshConsumed,fullImageFreshPopAxDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageFreshPopAxArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_fresh_pop_ax_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageFreshPopAxReturned profiles before).bus (fullImageFreshPopAxReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageFreshPopAxReturned,InputControl.afterInstruction,fullImageFreshPopAxRetired,
    ExecutionPhases.retire,fullImageFreshPopAxData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshPopAxConsumed,fullImageRetFreshConsumed,
    fullImageFreshPopAxDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_fresh_pop_ax_event_step
#print axioms SlispCompiler.Correctness.fullImage_fresh_pop_ax_returned_core
