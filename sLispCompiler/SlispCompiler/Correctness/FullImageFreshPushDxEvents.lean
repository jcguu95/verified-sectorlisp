import SlispCompiler.Correctness.FullImageFreshOpcodeRead
import SlispCompiler.Correctness.FullImageRamWriteWord

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageFreshPushDxDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .push (.reg .dx)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageFreshPushDxConsumed (machine : Machine) : Machine :=
  fullImageRetFreshConsumed machine

def fullImage_fresh_push_dx_parsed (machine : Machine)
    (fresh : machine.prefetch.bytes = [])
    (opcode : machine.arch.memory (fullImageRetCodeAddress machine) = 0x52)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageFreshPushDxConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := fullImageFreshOpcodeEvents machine 0x52
  bytes := [0x52]
  decoded := fullImageFreshPushDxDecoded
  actualParse := rfl
  exhausted := rfl
  read := fullImage_fresh_opcode_read machine 0x52 fresh opcode owner }

def fullImageFreshPushDxArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.push (.reg .dx)) 1 before

def fullImageFreshPushDxAddress (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .ss) (st.regs .sp-2)

def fullImageFreshPushDxWorld (st : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 st.memory (fullImageFreshPushDxAddress st) (st.regs .dx)

def fullImageFreshPushDxBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageFreshPushDxAddress st) (st.regs .dx)

theorem fullImage_fresh_push_dx_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageFreshPushDxDecoded.instruction
      st st.memory (fullImageFreshPushDxBeats st) (fullImageFreshPushDxArch st)
      (fullImageFreshPushDxWorld st) := by
  let out := StackBus.afterPush OperandBus.ramPlatform st (fullImageFreshPushDxWorld st)
  have read : OperandBus.Read OperandBus.ramPlatform (SectorLisp.X86.setReg st .sp (st.regs .sp-2))
      (OperandBus.freeze st none (.reg .dx : Operand .word)) (st.regs .dx) st.memory [] st.memory :=
    OperandBus.Read.wordRegister .dx st.memory
  have push : StackBus.PushWord OperandBus.ramPlatform
      (OperandBus.refresh OperandBus.ramPlatform st st.memory) st.memory (st.regs .dx)
      (fullImageFreshPushDxBeats st) out (fullImageFreshPushDxWorld st) :=
    StackBus.PushWord.bus _ _ _ _ _ rfl
      (fullImageRam_writeWord st.memory (fullImageFreshPushDxAddress st) (st.regs .dx))
  have data := StackBus.PushOperand.apply st out st.memory st.memory (fullImageFreshPushDxWorld st)
    (.reg .dx) (st.regs .dx) [] (fullImageFreshPushDxBeats st) read push
  simpa [fullImageFreshPushDxDecoded,fullImageFreshPushDxArch,ExecutionData.advance,ControlFlow.nextIP,
    out,StackBus.afterPush,OperandBus.ramPlatform,OperandBus.refresh,fullImageFreshPushDxWorld,
    fullImageFreshPushDxAddress,SectorLisp.X86.execute,SectorLisp.X86.readOperand,
    SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory] using
    (ExecutionData.Action.push (profiles := profiles) (length := 1) _ _ _ _ _ _ data)

def fullImageFreshPushDxData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageFreshPushDxConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageFreshPushDxWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageFreshPushDxData before).bus
    (fullImageFreshPushDxWorld before.bus.machine.arch),fullImageFreshPushDxWorld before.bus.machine.arch⟩

def fullImageFreshPushDxRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageFreshPushDxDecoded.instruction before.bus.machine
    (fullImageFreshPushDxWritten before) (fullImageFreshPushDxArch before.bus.machine.arch)

def fullImageFreshPushDxReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageFreshPushDxRetired profiles before) before.inputs

/-- PUSH stores actual DX at SS:SP-2, using either one word or two byte cycles. -/
theorem fullImage_fresh_push_dx_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (fresh : before.bus.machine.prefetch.bytes = [])
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x52)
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
      (.ordinary (.instruction (fullImageFreshOpcodeEvents before.bus.machine 0x52)
        (fullImageGcReadEpochEvents (fullImageFreshPushDxBeats before.bus.machine.arch))
        (fullImageFreshPushDxBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageFreshPushDxReturned profiles before)) := by
  let parsed := fullImage_fresh_push_dx_parsed before.bus.machine fresh opcode owner
  have dataGrant : BusControl.grantDecision (fullImageFreshPushDxData before).bus before.inputs.hold = none := by
    simpa [fullImageFreshPushDxData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageFreshPushDxConsumed,fullImageRetFreshConsumed,Prefetch.consume,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImageFreshPushDxData before)
    (inputs := before.inputs) (fullImageFreshPushDxAddress before.bus.machine.arch)
    (before.bus.machine.arch.regs .dx) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageFreshPushDxBeats before.bus.machine.arch))
      (fullImageFreshPushDxBeats before.bus.machine.arch)
      (fullImageFreshPushDxRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageFreshPushDxWritten before)
      (fullImageFreshPushDxArch before.bus.machine.arch) rfl history
      (fullImage_fresh_push_dx_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageFreshPushDxRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_fresh_push_dx_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageFreshPushDxReturned profiles before).bus.machine.prefetch.bytes = (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes ∧
    (fullImageFreshPushDxReturned profiles before).bus.machine.prefetch.nextOffset = (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset ∧
    (fullImageFreshPushDxReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp - 2 ∧
    (fullImageFreshPushDxReturned profiles before).bus.machine.arch.regs .dx = before.bus.machine.arch.regs .dx ∧
    (fullImageFreshPushDxReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageFreshPushDxReturned profiles before).bus.machine.arch.memory = fullImageFreshPushDxWorld before.bus.machine.arch ∧
    (fullImageFreshPushDxReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageFreshPushDxReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_fresh_push_dx_returned_core (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (next : before.bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip)
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x52) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageFreshPushDxReturned profiles before).bus.machine.arch := by
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip) = 0x52 := by
    simpa only [fullImageRetCodeAddress,next] using opcode
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch = 82 :: (SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat :: _ = _
    have zero : before.bus.machine.arch.ip+0 = before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,byte]; rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch) =
      some (.base (.base (.base (.core (.push (.reg .dx))))),1) := by rw [fetched]; rfl
  exact ⟨.base (.base (.base (.core (.push (.reg .dx))))),1,decoded,.base false (.base (.base (.core (.push (.reg .dx))))) 1 before.bus.machine.arch⟩
theorem fullImage_fresh_push_dx_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageFreshPushDxReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageFreshPushDxReturned profiles before).bus.machine.mode = .running ∧
    (fullImageFreshPushDxReturned profiles before).previousReset = before.previousReset ∧
    (fullImageFreshPushDxReturned profiles before).phase = before.phase ∧
    (fullImageFreshPushDxReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageFreshPushDxReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageFreshPushDxReturned profiles before).bus.machine.locked = false ∧
    (fullImageFreshPushDxReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_fresh_push_dx_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageFreshPushDxReturned profiles before).bus.machine.arch.flags
      (fullImageFreshPushDxReturned profiles before).bus.machine.pending (fullImageFreshPushDxReturned profiles before).bus.machine.recognition
      (fullImageFreshPushDxReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageFreshPushDxReturned,InputControl.afterInstruction,fullImageFreshPushDxRetired,ExecutionPhases.retire,fullImageFreshPushDxWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageFreshPushDxData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshPushDxConsumed,fullImageRetFreshConsumed,fullImageFreshPushDxDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageFreshPushDxArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_fresh_push_dx_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageFreshPushDxReturned profiles before).bus (fullImageFreshPushDxReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageFreshPushDxReturned,InputControl.afterInstruction,fullImageFreshPushDxRetired,
    ExecutionPhases.retire,fullImageFreshPushDxWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageFreshPushDxData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshPushDxConsumed,fullImageRetFreshConsumed,
    fullImageFreshPushDxDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

end SlispCompiler.Correctness
