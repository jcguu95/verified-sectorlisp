import SlispCompiler.Correctness.FullImageFreshOpcodeRead
import SlispCompiler.Correctness.FullImageRamWriteWord

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageQueuedPushDiDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .push (.reg .di)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageQueuedPushDiConsumed (machine : Machine) : Machine :=
  Prefetch.consume machine [] .firstByte

def fullImageQueuedPushDiEvents (_machine : Machine) : List PrefetchBus.Event := [.consumed true 0x57]

def fullImage_queued_push_di_parsed (machine : Machine)
    (queued : machine.prefetch.bytes = [0x57]) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageQueuedPushDiConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := fullImageQueuedPushDiEvents machine
  bytes := [0x57],decoded := fullImageQueuedPushDiDecoded,actualParse := rfl,exhausted := rfl
  read := PrefetchBus.ReadBytes.consume true _ _ _ _ _ [] [] [] queued (PrefetchBus.ReadBytes.done false _ _) }

def fullImageQueuedPushDiArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.push (.reg .di)) 1 before

def fullImageQueuedPushDiAddress (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .ss) (st.regs .sp-2)

def fullImageQueuedPushDiWorld (st : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 st.memory (fullImageQueuedPushDiAddress st) (st.regs .di)

def fullImageQueuedPushDiBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageQueuedPushDiAddress st) (st.regs .di)

theorem fullImage_queued_push_di_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageQueuedPushDiDecoded.instruction
      st st.memory (fullImageQueuedPushDiBeats st) (fullImageQueuedPushDiArch st)
      (fullImageQueuedPushDiWorld st) := by
  let out := StackBus.afterPush OperandBus.ramPlatform st (fullImageQueuedPushDiWorld st)
  have read : OperandBus.Read OperandBus.ramPlatform (SectorLisp.X86.setReg st .sp (st.regs .sp-2))
      (OperandBus.freeze st none (.reg .di : Operand .word)) (st.regs .di) st.memory [] st.memory :=
    OperandBus.Read.wordRegister .di st.memory
  have push : StackBus.PushWord OperandBus.ramPlatform
      (OperandBus.refresh OperandBus.ramPlatform st st.memory) st.memory (st.regs .di)
      (fullImageQueuedPushDiBeats st) out (fullImageQueuedPushDiWorld st) :=
    StackBus.PushWord.bus _ _ _ _ _ rfl
      (fullImageRam_writeWord st.memory (fullImageQueuedPushDiAddress st) (st.regs .di))
  have data := StackBus.PushOperand.apply st out st.memory st.memory (fullImageQueuedPushDiWorld st)
    (.reg .di) (st.regs .di) [] (fullImageQueuedPushDiBeats st) read push
  simpa [fullImageQueuedPushDiDecoded,fullImageQueuedPushDiArch,ExecutionData.advance,ControlFlow.nextIP,
    out,StackBus.afterPush,OperandBus.ramPlatform,OperandBus.refresh,fullImageQueuedPushDiWorld,
    fullImageQueuedPushDiAddress,SectorLisp.X86.execute,SectorLisp.X86.readOperand,
    SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory] using
    (ExecutionData.Action.push (profiles := profiles) (length := 1) _ _ _ _ _ _ data)

def fullImageQueuedPushDiData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageQueuedPushDiConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageQueuedPushDiWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageQueuedPushDiData before).bus
    (fullImageQueuedPushDiWorld before.bus.machine.arch),fullImageQueuedPushDiWorld before.bus.machine.arch⟩

def fullImageQueuedPushDiRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageQueuedPushDiDecoded.instruction before.bus.machine
    (fullImageQueuedPushDiWritten before) (fullImageQueuedPushDiArch before.bus.machine.arch)

def fullImageQueuedPushDiReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageQueuedPushDiRetired profiles before) before.inputs

/-- PUSH stores actual AX at SS:SP-2, using either one word or two byte cycles. -/
theorem fullImage_queued_push_di_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (queued : before.bus.machine.prefetch.bytes = [0x57])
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
      (.ordinary (.instruction (fullImageQueuedPushDiEvents before.bus.machine)
        (fullImageGcReadEpochEvents (fullImageQueuedPushDiBeats before.bus.machine.arch))
        (fullImageQueuedPushDiBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageQueuedPushDiReturned profiles before)) := by
  let parsed := fullImage_queued_push_di_parsed before.bus.machine queued
  have dataGrant : BusControl.grantDecision (fullImageQueuedPushDiData before).bus before.inputs.hold = none := by
    simpa [fullImageQueuedPushDiData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageQueuedPushDiConsumed,fullImageQueuedPushDiConsumed,Prefetch.consume,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImageQueuedPushDiData before)
    (inputs := before.inputs) (fullImageQueuedPushDiAddress before.bus.machine.arch)
    (before.bus.machine.arch.regs .di) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageQueuedPushDiBeats before.bus.machine.arch))
      (fullImageQueuedPushDiBeats before.bus.machine.arch)
      (fullImageQueuedPushDiRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageQueuedPushDiWritten before)
      (fullImageQueuedPushDiArch before.bus.machine.arch) rfl history
      (fullImage_queued_push_di_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageQueuedPushDiRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_queued_push_di_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageQueuedPushDiReturned profiles before).bus.machine.prefetch.bytes = (fullImageQueuedPushDiConsumed before.bus.machine).prefetch.bytes ∧
    (fullImageQueuedPushDiReturned profiles before).bus.machine.prefetch.nextOffset = (fullImageQueuedPushDiConsumed before.bus.machine).prefetch.nextOffset ∧
    (fullImageQueuedPushDiReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp - 2 ∧
    (fullImageQueuedPushDiReturned profiles before).bus.machine.arch.regs .di = before.bus.machine.arch.regs .di ∧
    (fullImageQueuedPushDiReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageQueuedPushDiReturned profiles before).bus.machine.arch.memory = fullImageQueuedPushDiWorld before.bus.machine.arch ∧
    (fullImageQueuedPushDiReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageQueuedPushDiReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_queued_push_di_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageQueuedPushDiReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageQueuedPushDiReturned profiles before).bus.machine.mode = .running ∧
    (fullImageQueuedPushDiReturned profiles before).previousReset = before.previousReset ∧
    (fullImageQueuedPushDiReturned profiles before).phase = before.phase ∧
    (fullImageQueuedPushDiReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageQueuedPushDiReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageQueuedPushDiReturned profiles before).bus.machine.locked = false ∧
    (fullImageQueuedPushDiReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_queued_push_di_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageQueuedPushDiReturned profiles before).bus.machine.arch.flags
      (fullImageQueuedPushDiReturned profiles before).bus.machine.pending (fullImageQueuedPushDiReturned profiles before).bus.machine.recognition
      (fullImageQueuedPushDiReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageQueuedPushDiReturned,InputControl.afterInstruction,fullImageQueuedPushDiRetired,ExecutionPhases.retire,fullImageQueuedPushDiWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageQueuedPushDiData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageQueuedPushDiConsumed,fullImageQueuedPushDiConsumed,fullImageQueuedPushDiDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageQueuedPushDiArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,
      Prefetch.consume,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_queued_push_di_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageQueuedPushDiReturned profiles before).bus (fullImageQueuedPushDiReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageQueuedPushDiReturned,InputControl.afterInstruction,fullImageQueuedPushDiRetired,
    ExecutionPhases.retire,fullImageQueuedPushDiWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageQueuedPushDiData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageQueuedPushDiConsumed,fullImageQueuedPushDiConsumed,
    fullImageQueuedPushDiDecoded,Retirement.finishData,Retirement.needsQueueReset,Prefetch.consume,unlocked] using noGrant

end SlispCompiler.Correctness
