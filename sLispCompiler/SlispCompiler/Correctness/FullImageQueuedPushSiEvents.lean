import SlispCompiler.Correctness.FullImageFreshOpcodeRead
import SlispCompiler.Correctness.FullImageRamWriteWord

/- Actual queued PUSH SI RAM execution. Aided by Muse Spark and Codex. -/
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageQueuedPushSiDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .push (.reg .si)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageQueuedPushSiConsumed (machine : Machine) : Machine :=
  Prefetch.consume machine [] .firstByte

def fullImageQueuedPushSiEvents (_machine : Machine) : List PrefetchBus.Event := [.consumed true 0x56]

def fullImage_queued_push_si_parsed (machine : Machine)
    (queued : machine.prefetch.bytes = [0x56]) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageQueuedPushSiConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := fullImageQueuedPushSiEvents machine
  bytes := [0x56],decoded := fullImageQueuedPushSiDecoded,actualParse := rfl,exhausted := rfl
  read := PrefetchBus.ReadBytes.consume true _ _ _ _ _ [] [] [] queued (PrefetchBus.ReadBytes.done false _ _) }

def fullImageQueuedPushSiArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.push (.reg .si)) 1 before

def fullImageQueuedPushSiAddress (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .ss) (st.regs .sp-2)

def fullImageQueuedPushSiWorld (st : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 st.memory (fullImageQueuedPushSiAddress st) (st.regs .si)

def fullImageQueuedPushSiBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageQueuedPushSiAddress st) (st.regs .si)

theorem fullImage_queued_push_si_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageQueuedPushSiDecoded.instruction
      st st.memory (fullImageQueuedPushSiBeats st) (fullImageQueuedPushSiArch st)
      (fullImageQueuedPushSiWorld st) := by
  let out := StackBus.afterPush OperandBus.ramPlatform st (fullImageQueuedPushSiWorld st)
  have read : OperandBus.Read OperandBus.ramPlatform (SectorLisp.X86.setReg st .sp (st.regs .sp-2))
      (OperandBus.freeze st none (.reg .si : Operand .word)) (st.regs .si) st.memory [] st.memory :=
    OperandBus.Read.wordRegister .si st.memory
  have push : StackBus.PushWord OperandBus.ramPlatform
      (OperandBus.refresh OperandBus.ramPlatform st st.memory) st.memory (st.regs .si)
      (fullImageQueuedPushSiBeats st) out (fullImageQueuedPushSiWorld st) :=
    StackBus.PushWord.bus _ _ _ _ _ rfl
      (fullImageRam_writeWord st.memory (fullImageQueuedPushSiAddress st) (st.regs .si))
  have data := StackBus.PushOperand.apply st out st.memory st.memory (fullImageQueuedPushSiWorld st)
    (.reg .si) (st.regs .si) [] (fullImageQueuedPushSiBeats st) read push
  simpa [fullImageQueuedPushSiDecoded,fullImageQueuedPushSiArch,ExecutionData.advance,ControlFlow.nextIP,
    out,StackBus.afterPush,OperandBus.ramPlatform,OperandBus.refresh,fullImageQueuedPushSiWorld,
    fullImageQueuedPushSiAddress,SectorLisp.X86.execute,SectorLisp.X86.readOperand,
    SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory] using
    (ExecutionData.Action.push (profiles := profiles) (length := 1) _ _ _ _ _ _ data)

def fullImageQueuedPushSiData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageQueuedPushSiConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageQueuedPushSiWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageQueuedPushSiData before).bus
    (fullImageQueuedPushSiWorld before.bus.machine.arch),fullImageQueuedPushSiWorld before.bus.machine.arch⟩

def fullImageQueuedPushSiRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageQueuedPushSiDecoded.instruction before.bus.machine
    (fullImageQueuedPushSiWritten before) (fullImageQueuedPushSiArch before.bus.machine.arch)

def fullImageQueuedPushSiReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageQueuedPushSiRetired profiles before) before.inputs

/-- PUSH stores actual SI at SS:SP-2, using either one word or two byte cycles. -/
theorem fullImage_queued_push_si_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (queued : before.bus.machine.prefetch.bytes = [0x56])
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
      (.ordinary (.instruction (fullImageQueuedPushSiEvents before.bus.machine)
        (fullImageGcReadEpochEvents (fullImageQueuedPushSiBeats before.bus.machine.arch))
        (fullImageQueuedPushSiBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageQueuedPushSiReturned profiles before)) := by
  let parsed := fullImage_queued_push_si_parsed before.bus.machine queued
  have dataGrant : BusControl.grantDecision (fullImageQueuedPushSiData before).bus before.inputs.hold = none := by
    simpa [fullImageQueuedPushSiData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageQueuedPushSiConsumed,Prefetch.consume,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImageQueuedPushSiData before)
    (inputs := before.inputs) (fullImageQueuedPushSiAddress before.bus.machine.arch)
    (before.bus.machine.arch.regs .si) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageQueuedPushSiBeats before.bus.machine.arch))
      (fullImageQueuedPushSiBeats before.bus.machine.arch)
      (fullImageQueuedPushSiRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageQueuedPushSiWritten before)
      (fullImageQueuedPushSiArch before.bus.machine.arch) rfl history
      (fullImage_queued_push_si_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageQueuedPushSiRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_queued_push_si_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageQueuedPushSiReturned profiles before).bus.machine.prefetch.bytes = (fullImageQueuedPushSiConsumed before.bus.machine).prefetch.bytes ∧
    (fullImageQueuedPushSiReturned profiles before).bus.machine.prefetch.nextOffset = (fullImageQueuedPushSiConsumed before.bus.machine).prefetch.nextOffset ∧
    (fullImageQueuedPushSiReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp - 2 ∧
    (fullImageQueuedPushSiReturned profiles before).bus.machine.arch.regs .si = before.bus.machine.arch.regs .si ∧
    (fullImageQueuedPushSiReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageQueuedPushSiReturned profiles before).bus.machine.arch.memory = fullImageQueuedPushSiWorld before.bus.machine.arch ∧
    (fullImageQueuedPushSiReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageQueuedPushSiReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_queued_push_si_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageQueuedPushSiReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageQueuedPushSiReturned profiles before).bus.machine.mode = .running ∧
    (fullImageQueuedPushSiReturned profiles before).previousReset = before.previousReset ∧
    (fullImageQueuedPushSiReturned profiles before).phase = before.phase ∧
    (fullImageQueuedPushSiReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageQueuedPushSiReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageQueuedPushSiReturned profiles before).bus.machine.locked = false ∧
    (fullImageQueuedPushSiReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_queued_push_si_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageQueuedPushSiReturned profiles before).bus.machine.arch.flags
      (fullImageQueuedPushSiReturned profiles before).bus.machine.pending (fullImageQueuedPushSiReturned profiles before).bus.machine.recognition
      (fullImageQueuedPushSiReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageQueuedPushSiReturned,InputControl.afterInstruction,fullImageQueuedPushSiRetired,ExecutionPhases.retire,fullImageQueuedPushSiWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageQueuedPushSiData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageQueuedPushSiConsumed,fullImageQueuedPushSiDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageQueuedPushSiArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,
      Prefetch.consume,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_queued_push_si_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageQueuedPushSiReturned profiles before).bus (fullImageQueuedPushSiReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageQueuedPushSiReturned,InputControl.afterInstruction,fullImageQueuedPushSiRetired,
    ExecutionPhases.retire,fullImageQueuedPushSiWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageQueuedPushSiData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageQueuedPushSiConsumed,
    fullImageQueuedPushSiDecoded,Retirement.finishData,Retirement.needsQueueReset,Prefetch.consume,unlocked] using noGrant

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_queued_push_si_action
#print axioms SlispCompiler.Correctness.fullImage_queued_push_si_event_step
#print axioms SlispCompiler.Correctness.fullImage_queued_push_si_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_queued_push_si_returned_control
#print axioms SlispCompiler.Correctness.fullImage_queued_push_si_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_queued_push_si_returned_noGrant
