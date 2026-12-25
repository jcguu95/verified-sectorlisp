import SlispCompiler.Correctness.FullImageFreshOpcodeRead
import SlispCompiler.Correctness.FullImageRamWriteWord

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageQueuedPushCxDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .push (.reg .cx)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageQueuedPushCxConsumed (machine : Machine) : Machine :=
  Prefetch.consume machine [] .firstByte

def fullImageQueuedPushCxEvents (_machine : Machine) : List PrefetchBus.Event := [.consumed true 0x51]

def fullImage_queued_push_cx_parsed (machine : Machine)
    (queued : machine.prefetch.bytes = [0x51]) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageQueuedPushCxConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := fullImageQueuedPushCxEvents machine
  bytes := [0x51],decoded := fullImageQueuedPushCxDecoded,actualParse := rfl,exhausted := rfl
  read := PrefetchBus.ReadBytes.consume true _ _ _ _ _ [] [] [] queued (PrefetchBus.ReadBytes.done false _ _) }

def fullImageQueuedPushCxArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.push (.reg .cx)) 1 before

def fullImageQueuedPushCxAddress (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .ss) (st.regs .sp-2)

def fullImageQueuedPushCxWorld (st : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 st.memory (fullImageQueuedPushCxAddress st) (st.regs .cx)

def fullImageQueuedPushCxBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageQueuedPushCxAddress st) (st.regs .cx)

theorem fullImage_queued_push_cx_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageQueuedPushCxDecoded.instruction
      st st.memory (fullImageQueuedPushCxBeats st) (fullImageQueuedPushCxArch st)
      (fullImageQueuedPushCxWorld st) := by
  let out := StackBus.afterPush OperandBus.ramPlatform st (fullImageQueuedPushCxWorld st)
  have read : OperandBus.Read OperandBus.ramPlatform (SectorLisp.X86.setReg st .sp (st.regs .sp-2))
      (OperandBus.freeze st none (.reg .cx : Operand .word)) (st.regs .cx) st.memory [] st.memory :=
    OperandBus.Read.wordRegister .cx st.memory
  have push : StackBus.PushWord OperandBus.ramPlatform
      (OperandBus.refresh OperandBus.ramPlatform st st.memory) st.memory (st.regs .cx)
      (fullImageQueuedPushCxBeats st) out (fullImageQueuedPushCxWorld st) :=
    StackBus.PushWord.bus _ _ _ _ _ rfl
      (fullImageRam_writeWord st.memory (fullImageQueuedPushCxAddress st) (st.regs .cx))
  have data := StackBus.PushOperand.apply st out st.memory st.memory (fullImageQueuedPushCxWorld st)
    (.reg .cx) (st.regs .cx) [] (fullImageQueuedPushCxBeats st) read push
  simpa [fullImageQueuedPushCxDecoded,fullImageQueuedPushCxArch,ExecutionData.advance,ControlFlow.nextIP,
    out,StackBus.afterPush,OperandBus.ramPlatform,OperandBus.refresh,fullImageQueuedPushCxWorld,
    fullImageQueuedPushCxAddress,SectorLisp.X86.execute,SectorLisp.X86.readOperand,
    SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory] using
    (ExecutionData.Action.push (profiles := profiles) (length := 1) _ _ _ _ _ _ data)

def fullImageQueuedPushCxData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageQueuedPushCxConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageQueuedPushCxWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageQueuedPushCxData before).bus
    (fullImageQueuedPushCxWorld before.bus.machine.arch),fullImageQueuedPushCxWorld before.bus.machine.arch⟩

def fullImageQueuedPushCxRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageQueuedPushCxDecoded.instruction before.bus.machine
    (fullImageQueuedPushCxWritten before) (fullImageQueuedPushCxArch before.bus.machine.arch)

def fullImageQueuedPushCxReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageQueuedPushCxRetired profiles before) before.inputs

/-- PUSH stores actual AX at SS:SP-2, using either one word or two byte cycles. -/
theorem fullImage_queued_push_cx_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (queued : before.bus.machine.prefetch.bytes = [0x51])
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
      (.ordinary (.instruction (fullImageQueuedPushCxEvents before.bus.machine)
        (fullImageGcReadEpochEvents (fullImageQueuedPushCxBeats before.bus.machine.arch))
        (fullImageQueuedPushCxBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageQueuedPushCxReturned profiles before)) := by
  let parsed := fullImage_queued_push_cx_parsed before.bus.machine queued
  have dataGrant : BusControl.grantDecision (fullImageQueuedPushCxData before).bus before.inputs.hold = none := by
    simpa [fullImageQueuedPushCxData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageQueuedPushCxConsumed,fullImageQueuedPushCxConsumed,Prefetch.consume,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImageQueuedPushCxData before)
    (inputs := before.inputs) (fullImageQueuedPushCxAddress before.bus.machine.arch)
    (before.bus.machine.arch.regs .cx) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageQueuedPushCxBeats before.bus.machine.arch))
      (fullImageQueuedPushCxBeats before.bus.machine.arch)
      (fullImageQueuedPushCxRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageQueuedPushCxWritten before)
      (fullImageQueuedPushCxArch before.bus.machine.arch) rfl history
      (fullImage_queued_push_cx_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageQueuedPushCxRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_queued_push_cx_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageQueuedPushCxReturned profiles before).bus.machine.prefetch.bytes = (fullImageQueuedPushCxConsumed before.bus.machine).prefetch.bytes ∧
    (fullImageQueuedPushCxReturned profiles before).bus.machine.prefetch.nextOffset = (fullImageQueuedPushCxConsumed before.bus.machine).prefetch.nextOffset ∧
    (fullImageQueuedPushCxReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp - 2 ∧
    (fullImageQueuedPushCxReturned profiles before).bus.machine.arch.regs .cx = before.bus.machine.arch.regs .cx ∧
    (fullImageQueuedPushCxReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageQueuedPushCxReturned profiles before).bus.machine.arch.memory = fullImageQueuedPushCxWorld before.bus.machine.arch ∧
    (fullImageQueuedPushCxReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageQueuedPushCxReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_queued_push_cx_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageQueuedPushCxReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageQueuedPushCxReturned profiles before).bus.machine.mode = .running ∧
    (fullImageQueuedPushCxReturned profiles before).previousReset = before.previousReset ∧
    (fullImageQueuedPushCxReturned profiles before).phase = before.phase ∧
    (fullImageQueuedPushCxReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageQueuedPushCxReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageQueuedPushCxReturned profiles before).bus.machine.locked = false ∧
    (fullImageQueuedPushCxReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_queued_push_cx_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageQueuedPushCxReturned profiles before).bus.machine.arch.flags
      (fullImageQueuedPushCxReturned profiles before).bus.machine.pending (fullImageQueuedPushCxReturned profiles before).bus.machine.recognition
      (fullImageQueuedPushCxReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageQueuedPushCxReturned,InputControl.afterInstruction,fullImageQueuedPushCxRetired,ExecutionPhases.retire,fullImageQueuedPushCxWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageQueuedPushCxData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageQueuedPushCxConsumed,fullImageQueuedPushCxConsumed,fullImageQueuedPushCxDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageQueuedPushCxArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,
      Prefetch.consume,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_queued_push_cx_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageQueuedPushCxReturned profiles before).bus (fullImageQueuedPushCxReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageQueuedPushCxReturned,InputControl.afterInstruction,fullImageQueuedPushCxRetired,
    ExecutionPhases.retire,fullImageQueuedPushCxWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageQueuedPushCxData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageQueuedPushCxConsumed,fullImageQueuedPushCxConsumed,
    fullImageQueuedPushCxDecoded,Retirement.finishData,Retirement.needsQueueReset,Prefetch.consume,unlocked] using noGrant

end SlispCompiler.Correctness
