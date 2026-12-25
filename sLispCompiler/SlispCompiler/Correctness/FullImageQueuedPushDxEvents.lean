/- Aided by Muse Spark and Codex. -/
import SlispCompiler.Correctness.FullImageFreshOpcodeRead
import SlispCompiler.Correctness.FullImageRamWriteWord

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageQueuedPushDxDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .push (.reg .dx)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageQueuedPushDxConsumed (machine : Machine) : Machine :=
  Prefetch.consume machine [] .firstByte

def fullImageQueuedPushDxEvents (_machine : Machine) : List PrefetchBus.Event := [.consumed true 0x52]

def fullImage_queued_push_dx_parsed (machine : Machine)
    (queued : machine.prefetch.bytes = [0x52]) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageQueuedPushDxConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := fullImageQueuedPushDxEvents machine
  bytes := [0x52],decoded := fullImageQueuedPushDxDecoded,actualParse := rfl,exhausted := rfl
  read := PrefetchBus.ReadBytes.consume true _ _ _ _ _ [] [] [] queued (PrefetchBus.ReadBytes.done false _ _) }

def fullImageQueuedPushDxArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.push (.reg .dx)) 1 before

def fullImageQueuedPushDxAddress (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .ss) (st.regs .sp-2)

def fullImageQueuedPushDxWorld (st : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 st.memory (fullImageQueuedPushDxAddress st) (st.regs .dx)

def fullImageQueuedPushDxBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageQueuedPushDxAddress st) (st.regs .dx)

theorem fullImage_queued_push_dx_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageQueuedPushDxDecoded.instruction
      st st.memory (fullImageQueuedPushDxBeats st) (fullImageQueuedPushDxArch st)
      (fullImageQueuedPushDxWorld st) := by
  let out := StackBus.afterPush OperandBus.ramPlatform st (fullImageQueuedPushDxWorld st)
  have read : OperandBus.Read OperandBus.ramPlatform (SectorLisp.X86.setReg st .sp (st.regs .sp-2))
      (OperandBus.freeze st none (.reg .dx : Operand .word)) (st.regs .dx) st.memory [] st.memory :=
    OperandBus.Read.wordRegister .dx st.memory
  have push : StackBus.PushWord OperandBus.ramPlatform
      (OperandBus.refresh OperandBus.ramPlatform st st.memory) st.memory (st.regs .dx)
      (fullImageQueuedPushDxBeats st) out (fullImageQueuedPushDxWorld st) :=
    StackBus.PushWord.bus _ _ _ _ _ rfl
      (fullImageRam_writeWord st.memory (fullImageQueuedPushDxAddress st) (st.regs .dx))
  have data := StackBus.PushOperand.apply st out st.memory st.memory (fullImageQueuedPushDxWorld st)
    (.reg .dx) (st.regs .dx) [] (fullImageQueuedPushDxBeats st) read push
  simpa [fullImageQueuedPushDxDecoded,fullImageQueuedPushDxArch,ExecutionData.advance,ControlFlow.nextIP,
    out,StackBus.afterPush,OperandBus.ramPlatform,OperandBus.refresh,fullImageQueuedPushDxWorld,
    fullImageQueuedPushDxAddress,SectorLisp.X86.execute,SectorLisp.X86.readOperand,
    SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory] using
    (ExecutionData.Action.push (profiles := profiles) (length := 1) _ _ _ _ _ _ data)

def fullImageQueuedPushDxData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageQueuedPushDxConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageQueuedPushDxWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageQueuedPushDxData before).bus
    (fullImageQueuedPushDxWorld before.bus.machine.arch),fullImageQueuedPushDxWorld before.bus.machine.arch⟩

def fullImageQueuedPushDxRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageQueuedPushDxDecoded.instruction before.bus.machine
    (fullImageQueuedPushDxWritten before) (fullImageQueuedPushDxArch before.bus.machine.arch)

def fullImageQueuedPushDxReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageQueuedPushDxRetired profiles before) before.inputs

/-- PUSH stores actual AX at SS:SP-2, using either one word or two byte cycles. -/
theorem fullImage_queued_push_dx_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (queued : before.bus.machine.prefetch.bytes = [0x52])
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
      (.ordinary (.instruction (fullImageQueuedPushDxEvents before.bus.machine)
        (fullImageGcReadEpochEvents (fullImageQueuedPushDxBeats before.bus.machine.arch))
        (fullImageQueuedPushDxBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageQueuedPushDxReturned profiles before)) := by
  let parsed := fullImage_queued_push_dx_parsed before.bus.machine queued
  have dataGrant : BusControl.grantDecision (fullImageQueuedPushDxData before).bus before.inputs.hold = none := by
    simpa [fullImageQueuedPushDxData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageQueuedPushDxConsumed,fullImageQueuedPushDxConsumed,Prefetch.consume,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImageQueuedPushDxData before)
    (inputs := before.inputs) (fullImageQueuedPushDxAddress before.bus.machine.arch)
    (before.bus.machine.arch.regs .dx) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageQueuedPushDxBeats before.bus.machine.arch))
      (fullImageQueuedPushDxBeats before.bus.machine.arch)
      (fullImageQueuedPushDxRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageQueuedPushDxWritten before)
      (fullImageQueuedPushDxArch before.bus.machine.arch) rfl history
      (fullImage_queued_push_dx_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageQueuedPushDxRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_queued_push_dx_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageQueuedPushDxReturned profiles before).bus.machine.prefetch.bytes = (fullImageQueuedPushDxConsumed before.bus.machine).prefetch.bytes ∧
    (fullImageQueuedPushDxReturned profiles before).bus.machine.prefetch.nextOffset = (fullImageQueuedPushDxConsumed before.bus.machine).prefetch.nextOffset ∧
    (fullImageQueuedPushDxReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp - 2 ∧
    (fullImageQueuedPushDxReturned profiles before).bus.machine.arch.regs .dx = before.bus.machine.arch.regs .dx ∧
    (fullImageQueuedPushDxReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageQueuedPushDxReturned profiles before).bus.machine.arch.memory = fullImageQueuedPushDxWorld before.bus.machine.arch ∧
    (fullImageQueuedPushDxReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageQueuedPushDxReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_queued_push_dx_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageQueuedPushDxReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageQueuedPushDxReturned profiles before).bus.machine.mode = .running ∧
    (fullImageQueuedPushDxReturned profiles before).previousReset = before.previousReset ∧
    (fullImageQueuedPushDxReturned profiles before).phase = before.phase ∧
    (fullImageQueuedPushDxReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageQueuedPushDxReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageQueuedPushDxReturned profiles before).bus.machine.locked = false ∧
    (fullImageQueuedPushDxReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_queued_push_dx_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageQueuedPushDxReturned profiles before).bus.machine.arch.flags
      (fullImageQueuedPushDxReturned profiles before).bus.machine.pending (fullImageQueuedPushDxReturned profiles before).bus.machine.recognition
      (fullImageQueuedPushDxReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageQueuedPushDxReturned,InputControl.afterInstruction,fullImageQueuedPushDxRetired,ExecutionPhases.retire,fullImageQueuedPushDxWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageQueuedPushDxData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageQueuedPushDxConsumed,fullImageQueuedPushDxConsumed,fullImageQueuedPushDxDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageQueuedPushDxArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,
      Prefetch.consume,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_queued_push_dx_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageQueuedPushDxReturned profiles before).bus (fullImageQueuedPushDxReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageQueuedPushDxReturned,InputControl.afterInstruction,fullImageQueuedPushDxRetired,
    ExecutionPhases.retire,fullImageQueuedPushDxWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageQueuedPushDxData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageQueuedPushDxConsumed,fullImageQueuedPushDxConsumed,
    fullImageQueuedPushDxDecoded,Retirement.finishData,Retirement.needsQueueReset,Prefetch.consume,unlocked] using noGrant

end SlispCompiler.Correctness
