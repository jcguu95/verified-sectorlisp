import SlispCompiler.Correctness.FullImageFreshOpcodeRead
import SlispCompiler.Correctness.FullImageRamWriteWord

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageFreshPushDiDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .push (.reg .di)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageFreshPushDiConsumed (machine : Machine) : Machine :=
  fullImageRetFreshConsumed machine

def fullImage_fresh_push_di_parsed (machine : Machine)
    (fresh : machine.prefetch.bytes = [])
    (opcode : machine.arch.memory (fullImageRetCodeAddress machine) = 0x57)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageFreshPushDiConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := fullImageFreshOpcodeEvents machine 0x57
  bytes := [0x57]
  decoded := fullImageFreshPushDiDecoded
  actualParse := rfl
  exhausted := rfl
  read := fullImage_fresh_opcode_read machine 0x57 fresh opcode owner }

def fullImageFreshPushDiArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.push (.reg .di)) 1 before

def fullImageFreshPushDiAddress (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .ss) (st.regs .sp-2)

def fullImageFreshPushDiWorld (st : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 st.memory (fullImageFreshPushDiAddress st) (st.regs .di)

def fullImageFreshPushDiBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageFreshPushDiAddress st) (st.regs .di)

theorem fullImage_fresh_push_di_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageFreshPushDiDecoded.instruction
      st st.memory (fullImageFreshPushDiBeats st) (fullImageFreshPushDiArch st)
      (fullImageFreshPushDiWorld st) := by
  let out := StackBus.afterPush OperandBus.ramPlatform st (fullImageFreshPushDiWorld st)
  have read : OperandBus.Read OperandBus.ramPlatform (SectorLisp.X86.setReg st .sp (st.regs .sp-2))
      (OperandBus.freeze st none (.reg .di : Operand .word)) (st.regs .di) st.memory [] st.memory :=
    OperandBus.Read.wordRegister .di st.memory
  have push : StackBus.PushWord OperandBus.ramPlatform
      (OperandBus.refresh OperandBus.ramPlatform st st.memory) st.memory (st.regs .di)
      (fullImageFreshPushDiBeats st) out (fullImageFreshPushDiWorld st) :=
    StackBus.PushWord.bus _ _ _ _ _ rfl
      (fullImageRam_writeWord st.memory (fullImageFreshPushDiAddress st) (st.regs .di))
  have data := StackBus.PushOperand.apply st out st.memory st.memory (fullImageFreshPushDiWorld st)
    (.reg .di) (st.regs .di) [] (fullImageFreshPushDiBeats st) read push
  simpa [fullImageFreshPushDiDecoded,fullImageFreshPushDiArch,ExecutionData.advance,ControlFlow.nextIP,
    out,StackBus.afterPush,OperandBus.ramPlatform,OperandBus.refresh,fullImageFreshPushDiWorld,
    fullImageFreshPushDiAddress,SectorLisp.X86.execute,SectorLisp.X86.readOperand,
    SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory] using
    (ExecutionData.Action.push (profiles := profiles) (length := 1) _ _ _ _ _ _ data)

def fullImageFreshPushDiData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageFreshPushDiConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageFreshPushDiWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageFreshPushDiData before).bus
    (fullImageFreshPushDiWorld before.bus.machine.arch),fullImageFreshPushDiWorld before.bus.machine.arch⟩

def fullImageFreshPushDiRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageFreshPushDiDecoded.instruction before.bus.machine
    (fullImageFreshPushDiWritten before) (fullImageFreshPushDiArch before.bus.machine.arch)

def fullImageFreshPushDiReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageFreshPushDiRetired profiles before) before.inputs

/-- PUSH stores actual DI at SS:SP-2, using either one word or two byte cycles. -/
theorem fullImage_fresh_push_di_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (fresh : before.bus.machine.prefetch.bytes = [])
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x57)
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
      (.ordinary (.instruction (fullImageFreshOpcodeEvents before.bus.machine 0x57)
        (fullImageGcReadEpochEvents (fullImageFreshPushDiBeats before.bus.machine.arch))
        (fullImageFreshPushDiBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageFreshPushDiReturned profiles before)) := by
  let parsed := fullImage_fresh_push_di_parsed before.bus.machine fresh opcode owner
  have dataGrant : BusControl.grantDecision (fullImageFreshPushDiData before).bus before.inputs.hold = none := by
    simpa [fullImageFreshPushDiData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageFreshPushDiConsumed,fullImageRetFreshConsumed,Prefetch.consume,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImageFreshPushDiData before)
    (inputs := before.inputs) (fullImageFreshPushDiAddress before.bus.machine.arch)
    (before.bus.machine.arch.regs .di) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageFreshPushDiBeats before.bus.machine.arch))
      (fullImageFreshPushDiBeats before.bus.machine.arch)
      (fullImageFreshPushDiRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageFreshPushDiWritten before)
      (fullImageFreshPushDiArch before.bus.machine.arch) rfl history
      (fullImage_fresh_push_di_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageFreshPushDiRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_fresh_push_di_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageFreshPushDiReturned profiles before).bus.machine.prefetch.bytes = (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes ∧
    (fullImageFreshPushDiReturned profiles before).bus.machine.prefetch.nextOffset = (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset ∧
    (fullImageFreshPushDiReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp - 2 ∧
    (fullImageFreshPushDiReturned profiles before).bus.machine.arch.regs .di = before.bus.machine.arch.regs .di ∧
    (fullImageFreshPushDiReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageFreshPushDiReturned profiles before).bus.machine.arch.memory = fullImageFreshPushDiWorld before.bus.machine.arch ∧
    (fullImageFreshPushDiReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageFreshPushDiReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_fresh_push_di_returned_core (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (next : before.bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip)
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x57) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageFreshPushDiReturned profiles before).bus.machine.arch := by
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip) = 0x57 := by
    simpa only [fullImageRetCodeAddress,next] using opcode
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch = 87 :: (SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat :: _ = _
    have zero : before.bus.machine.arch.ip+0 = before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,byte]; rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch) =
      some (.base (.base (.base (.core (.push (.reg .di))))),1) := by rw [fetched]; rfl
  exact ⟨.base (.base (.base (.core (.push (.reg .di))))),1,decoded,.base false (.base (.base (.core (.push (.reg .di))))) 1 before.bus.machine.arch⟩
theorem fullImage_fresh_push_di_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageFreshPushDiReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageFreshPushDiReturned profiles before).bus.machine.mode = .running ∧
    (fullImageFreshPushDiReturned profiles before).previousReset = before.previousReset ∧
    (fullImageFreshPushDiReturned profiles before).phase = before.phase ∧
    (fullImageFreshPushDiReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageFreshPushDiReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageFreshPushDiReturned profiles before).bus.machine.locked = false ∧
    (fullImageFreshPushDiReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_fresh_push_di_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageFreshPushDiReturned profiles before).bus.machine.arch.flags
      (fullImageFreshPushDiReturned profiles before).bus.machine.pending (fullImageFreshPushDiReturned profiles before).bus.machine.recognition
      (fullImageFreshPushDiReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageFreshPushDiReturned,InputControl.afterInstruction,fullImageFreshPushDiRetired,ExecutionPhases.retire,fullImageFreshPushDiWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageFreshPushDiData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshPushDiConsumed,fullImageRetFreshConsumed,fullImageFreshPushDiDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageFreshPushDiArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_fresh_push_di_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageFreshPushDiReturned profiles before).bus (fullImageFreshPushDiReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageFreshPushDiReturned,InputControl.afterInstruction,fullImageFreshPushDiRetired,
    ExecutionPhases.retire,fullImageFreshPushDiWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageFreshPushDiData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshPushDiConsumed,fullImageRetFreshConsumed,
    fullImageFreshPushDiDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

end SlispCompiler.Correctness
