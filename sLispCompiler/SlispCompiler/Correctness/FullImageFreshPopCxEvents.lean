import SlispCompiler.Correctness.FullImageFreshOpcodeRead
import SlispCompiler.Correctness.FullImageGcPopEventBridge

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageFreshPopCxDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .pop (.reg .cx)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageFreshPopCxConsumed (machine : Machine) : Machine :=
  fullImageRetFreshConsumed machine

def fullImage_fresh_pop_cx_parsed (machine : Machine)
    (fresh : machine.prefetch.bytes = [])
    (opcode : machine.arch.memory (fullImageRetCodeAddress machine) = 0x59)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageFreshPopCxConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := fullImageFreshOpcodeEvents machine 0x59
  bytes := [0x59]
  decoded := fullImageFreshPopCxDecoded
  actualParse := rfl
  exhausted := rfl
  read := fullImage_fresh_opcode_read machine 0x59 fresh opcode owner }

def fullImageFreshPopCxArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.pop .cx) 1 before

theorem fullImage_fresh_pop_cx_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageFreshPopCxDecoded.instruction
      before before.memory (fullImageGcStackReadBeats before) (fullImageFreshPopCxArch before) before.memory := by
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

def fullImageFreshPopCxData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageFreshPopCxConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageFreshPopCxRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageFreshPopCxDecoded.instruction before.bus.machine
    (fullImageFreshPopCxData before) (fullImageFreshPopCxArch before.bus.machine.arch)

def fullImageFreshPopCxReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageFreshPopCxRetired profiles before) before.inputs

/-- POP reads the actual SS:oldSP in one word cycle or two byte cycles.
Both source-authority POP-SP policies agree for the real CX destination. -/
theorem fullImage_fresh_pop_cx_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (fresh : before.bus.machine.prefetch.bytes = [])
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x59)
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
      (.ordinary (.instruction (fullImageFreshOpcodeEvents before.bus.machine 0x59)
        (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
        (fullImageGcStackReadBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageFreshPopCxReturned profiles before)) := by
  let parsed := fullImage_fresh_pop_cx_parsed before.bus.machine fresh opcode owner
  have dataGrant : BusControl.grantDecision (fullImageFreshPopCxData before).bus before.inputs.hold = none := by
    simpa [fullImageFreshPopCxData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageFreshPopCxConsumed,fullImageRetFreshConsumed,Prefetch.consume,BusControl.grantDecision] using noGrant
  have history := fullImageGcStack_read_epoch (before := fullImageFreshPopCxData before)
    (inputs := before.inputs) rfl noReset owner idle dataGrant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
      (fullImageGcStackReadBeats before.bus.machine.arch)
      (fullImageFreshPopCxRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageFreshPopCxData before)
      (fullImageFreshPopCxArch before.bus.machine.arch) rfl history
      (fullImage_fresh_pop_cx_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageFreshPopCxRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_fresh_pop_cx_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageFreshPopCxReturned profiles before).bus.machine.prefetch.bytes = (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes ∧
    (fullImageFreshPopCxReturned profiles before).bus.machine.prefetch.nextOffset = (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset ∧
    (fullImageFreshPopCxReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp + 2 ∧
    (fullImageFreshPopCxReturned profiles before).bus.machine.arch.regs .cx = fullImageGcStackWord before.bus.machine.arch ∧
    (fullImageFreshPopCxReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageFreshPopCxReturned profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageFreshPopCxReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageFreshPopCxReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_fresh_pop_cx_returned_core (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (next : before.bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip)
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x59) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageFreshPopCxReturned profiles before).bus.machine.arch := by
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip) = 0x59 := by
    simpa only [fullImageRetCodeAddress,next] using opcode
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch = 89 :: (SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat :: _ = _
    have zero : before.bus.machine.arch.ip+0 = before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,byte]; rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch) =
      some (.base (.base (.base (.core (.pop .cx)))),1) := by rw [fetched]; rfl
  exact ⟨.base (.base (.base (.core (.pop .cx)))),1,decoded,.base false (.base (.base (.core (.pop .cx)))) 1 before.bus.machine.arch⟩
theorem fullImage_fresh_pop_cx_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageFreshPopCxReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageFreshPopCxReturned profiles before).bus.machine.mode = .running ∧
    (fullImageFreshPopCxReturned profiles before).previousReset = before.previousReset ∧
    (fullImageFreshPopCxReturned profiles before).phase = before.phase ∧
    (fullImageFreshPopCxReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageFreshPopCxReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageFreshPopCxReturned profiles before).bus.machine.locked = false ∧
    (fullImageFreshPopCxReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_fresh_pop_cx_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageFreshPopCxReturned profiles before).bus.machine.arch.flags
      (fullImageFreshPopCxReturned profiles before).bus.machine.pending (fullImageFreshPopCxReturned profiles before).bus.machine.recognition
      (fullImageFreshPopCxReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageFreshPopCxReturned,InputControl.afterInstruction,fullImageFreshPopCxRetired,ExecutionPhases.retire,fullImageFreshPopCxData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshPopCxConsumed,fullImageRetFreshConsumed,fullImageFreshPopCxDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageFreshPopCxArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_fresh_pop_cx_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageFreshPopCxReturned profiles before).bus (fullImageFreshPopCxReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageFreshPopCxReturned,InputControl.afterInstruction,fullImageFreshPopCxRetired,
    ExecutionPhases.retire,fullImageFreshPopCxData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshPopCxConsumed,fullImageRetFreshConsumed,
    fullImageFreshPopCxDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_fresh_pop_cx_action
#print axioms SlispCompiler.Correctness.fullImage_fresh_pop_cx_event_step
#print axioms SlispCompiler.Correctness.fullImage_fresh_pop_cx_returned_core
#print axioms SlispCompiler.Correctness.fullImage_fresh_pop_cx_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_fresh_pop_cx_returned_noGrant
