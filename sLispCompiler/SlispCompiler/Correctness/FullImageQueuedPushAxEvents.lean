import SlispCompiler.Correctness.FullImageFreshOpcodeRead
import SlispCompiler.Correctness.FullImageRamWriteWord

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageQueuedPushAxDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .push (.reg .ax)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageQueuedPushAxConsumed (machine : Machine) : Machine :=
  Prefetch.consume machine [] .firstByte

def fullImageQueuedPushAxEvents (_machine : Machine) : List PrefetchBus.Event := [.consumed true 0x50]

def fullImage_queued_push_ax_parsed (machine : Machine)
    (queued : machine.prefetch.bytes = [0x50]) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageQueuedPushAxConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := fullImageQueuedPushAxEvents machine
  bytes := [0x50],decoded := fullImageQueuedPushAxDecoded,actualParse := rfl,exhausted := rfl
  read := PrefetchBus.ReadBytes.consume true _ _ _ _ _ [] [] [] queued (PrefetchBus.ReadBytes.done false _ _) }

def fullImageQueuedPushAxArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.push (.reg .ax)) 1 before

def fullImageQueuedPushAxAddress (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .ss) (st.regs .sp-2)

def fullImageQueuedPushAxWorld (st : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 st.memory (fullImageQueuedPushAxAddress st) (st.regs .ax)

def fullImageQueuedPushAxBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageQueuedPushAxAddress st) (st.regs .ax)

theorem fullImage_queued_push_ax_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageQueuedPushAxDecoded.instruction
      st st.memory (fullImageQueuedPushAxBeats st) (fullImageQueuedPushAxArch st)
      (fullImageQueuedPushAxWorld st) := by
  let out := StackBus.afterPush OperandBus.ramPlatform st (fullImageQueuedPushAxWorld st)
  have read : OperandBus.Read OperandBus.ramPlatform (SectorLisp.X86.setReg st .sp (st.regs .sp-2))
      (OperandBus.freeze st none (.reg .ax : Operand .word)) (st.regs .ax) st.memory [] st.memory :=
    OperandBus.Read.wordRegister .ax st.memory
  have push : StackBus.PushWord OperandBus.ramPlatform
      (OperandBus.refresh OperandBus.ramPlatform st st.memory) st.memory (st.regs .ax)
      (fullImageQueuedPushAxBeats st) out (fullImageQueuedPushAxWorld st) :=
    StackBus.PushWord.bus _ _ _ _ _ rfl
      (fullImageRam_writeWord st.memory (fullImageQueuedPushAxAddress st) (st.regs .ax))
  have data := StackBus.PushOperand.apply st out st.memory st.memory (fullImageQueuedPushAxWorld st)
    (.reg .ax) (st.regs .ax) [] (fullImageQueuedPushAxBeats st) read push
  simpa [fullImageQueuedPushAxDecoded,fullImageQueuedPushAxArch,ExecutionData.advance,ControlFlow.nextIP,
    out,StackBus.afterPush,OperandBus.ramPlatform,OperandBus.refresh,fullImageQueuedPushAxWorld,
    fullImageQueuedPushAxAddress,SectorLisp.X86.execute,SectorLisp.X86.readOperand,
    SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory] using
    (ExecutionData.Action.push (profiles := profiles) (length := 1) _ _ _ _ _ _ data)

def fullImageQueuedPushAxData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageQueuedPushAxConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageQueuedPushAxWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageQueuedPushAxData before).bus
    (fullImageQueuedPushAxWorld before.bus.machine.arch),fullImageQueuedPushAxWorld before.bus.machine.arch⟩

def fullImageQueuedPushAxRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageQueuedPushAxDecoded.instruction before.bus.machine
    (fullImageQueuedPushAxWritten before) (fullImageQueuedPushAxArch before.bus.machine.arch)

def fullImageQueuedPushAxReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageQueuedPushAxRetired profiles before) before.inputs

/-- PUSH stores actual AX at SS:SP-2, using either one word or two byte cycles. -/
theorem fullImage_queued_push_ax_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (queued : before.bus.machine.prefetch.bytes = [0x50])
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
      (.ordinary (.instruction (fullImageQueuedPushAxEvents before.bus.machine)
        (fullImageGcReadEpochEvents (fullImageQueuedPushAxBeats before.bus.machine.arch))
        (fullImageQueuedPushAxBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageQueuedPushAxReturned profiles before)) := by
  let parsed := fullImage_queued_push_ax_parsed before.bus.machine queued
  have dataGrant : BusControl.grantDecision (fullImageQueuedPushAxData before).bus before.inputs.hold = none := by
    simpa [fullImageQueuedPushAxData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageQueuedPushAxConsumed,fullImageQueuedPushAxConsumed,Prefetch.consume,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImageQueuedPushAxData before)
    (inputs := before.inputs) (fullImageQueuedPushAxAddress before.bus.machine.arch)
    (before.bus.machine.arch.regs .ax) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageQueuedPushAxBeats before.bus.machine.arch))
      (fullImageQueuedPushAxBeats before.bus.machine.arch)
      (fullImageQueuedPushAxRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageQueuedPushAxWritten before)
      (fullImageQueuedPushAxArch before.bus.machine.arch) rfl history
      (fullImage_queued_push_ax_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageQueuedPushAxRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_queued_push_ax_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageQueuedPushAxReturned profiles before).bus.machine.prefetch.bytes = (fullImageQueuedPushAxConsumed before.bus.machine).prefetch.bytes ∧
    (fullImageQueuedPushAxReturned profiles before).bus.machine.prefetch.nextOffset = (fullImageQueuedPushAxConsumed before.bus.machine).prefetch.nextOffset ∧
    (fullImageQueuedPushAxReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp - 2 ∧
    (fullImageQueuedPushAxReturned profiles before).bus.machine.arch.regs .ax = before.bus.machine.arch.regs .ax ∧
    (fullImageQueuedPushAxReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageQueuedPushAxReturned profiles before).bus.machine.arch.memory = fullImageQueuedPushAxWorld before.bus.machine.arch ∧
    (fullImageQueuedPushAxReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageQueuedPushAxReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_queued_push_ax_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageQueuedPushAxReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageQueuedPushAxReturned profiles before).bus.machine.mode = .running ∧
    (fullImageQueuedPushAxReturned profiles before).previousReset = before.previousReset ∧
    (fullImageQueuedPushAxReturned profiles before).phase = before.phase ∧
    (fullImageQueuedPushAxReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageQueuedPushAxReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageQueuedPushAxReturned profiles before).bus.machine.locked = false ∧
    (fullImageQueuedPushAxReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_queued_push_ax_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageQueuedPushAxReturned profiles before).bus.machine.arch.flags
      (fullImageQueuedPushAxReturned profiles before).bus.machine.pending (fullImageQueuedPushAxReturned profiles before).bus.machine.recognition
      (fullImageQueuedPushAxReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageQueuedPushAxReturned,InputControl.afterInstruction,fullImageQueuedPushAxRetired,ExecutionPhases.retire,fullImageQueuedPushAxWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageQueuedPushAxData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageQueuedPushAxConsumed,fullImageQueuedPushAxConsumed,fullImageQueuedPushAxDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageQueuedPushAxArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,
      Prefetch.consume,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_queued_push_ax_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageQueuedPushAxReturned profiles before).bus (fullImageQueuedPushAxReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageQueuedPushAxReturned,InputControl.afterInstruction,fullImageQueuedPushAxRetired,
    ExecutionPhases.retire,fullImageQueuedPushAxWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageQueuedPushAxData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageQueuedPushAxConsumed,fullImageQueuedPushAxConsumed,
    fullImageQueuedPushAxDecoded,Retirement.finishData,Retirement.needsQueueReset,Prefetch.consume,unlocked] using noGrant

end SlispCompiler.Correctness
