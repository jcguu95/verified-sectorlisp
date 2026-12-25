import SlispCompiler.Correctness.FullImageFreshOpcodeRead
import SlispCompiler.Correctness.FullImageRamWriteWord

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageFreshPushCxDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .push (.reg .cx)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageFreshPushCxConsumed (machine : Machine) : Machine :=
  fullImageRetFreshConsumed machine

def fullImage_fresh_push_cx_parsed (machine : Machine)
    (fresh : machine.prefetch.bytes = [])
    (opcode : machine.arch.memory (fullImageRetCodeAddress machine) = 0x51)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageFreshPushCxConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := fullImageFreshOpcodeEvents machine 0x51
  bytes := [0x51]
  decoded := fullImageFreshPushCxDecoded
  actualParse := rfl
  exhausted := rfl
  read := fullImage_fresh_opcode_read machine 0x51 fresh opcode owner }

def fullImageFreshPushCxArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.push (.reg .cx)) 1 before

def fullImageFreshPushCxAddress (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .ss) (st.regs .sp-2)

def fullImageFreshPushCxWorld (st : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 st.memory (fullImageFreshPushCxAddress st) (st.regs .cx)

def fullImageFreshPushCxBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageFreshPushCxAddress st) (st.regs .cx)

theorem fullImage_fresh_push_cx_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageFreshPushCxDecoded.instruction
      st st.memory (fullImageFreshPushCxBeats st) (fullImageFreshPushCxArch st)
      (fullImageFreshPushCxWorld st) := by
  let out := StackBus.afterPush OperandBus.ramPlatform st (fullImageFreshPushCxWorld st)
  have read : OperandBus.Read OperandBus.ramPlatform (SectorLisp.X86.setReg st .sp (st.regs .sp-2))
      (OperandBus.freeze st none (.reg .cx : Operand .word)) (st.regs .cx) st.memory [] st.memory :=
    OperandBus.Read.wordRegister .cx st.memory
  have push : StackBus.PushWord OperandBus.ramPlatform
      (OperandBus.refresh OperandBus.ramPlatform st st.memory) st.memory (st.regs .cx)
      (fullImageFreshPushCxBeats st) out (fullImageFreshPushCxWorld st) :=
    StackBus.PushWord.bus _ _ _ _ _ rfl
      (fullImageRam_writeWord st.memory (fullImageFreshPushCxAddress st) (st.regs .cx))
  have data := StackBus.PushOperand.apply st out st.memory st.memory (fullImageFreshPushCxWorld st)
    (.reg .cx) (st.regs .cx) [] (fullImageFreshPushCxBeats st) read push
  simpa [fullImageFreshPushCxDecoded,fullImageFreshPushCxArch,ExecutionData.advance,ControlFlow.nextIP,
    out,StackBus.afterPush,OperandBus.ramPlatform,OperandBus.refresh,fullImageFreshPushCxWorld,
    fullImageFreshPushCxAddress,SectorLisp.X86.execute,SectorLisp.X86.readOperand,
    SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory] using
    (ExecutionData.Action.push (profiles := profiles) (length := 1) _ _ _ _ _ _ data)

def fullImageFreshPushCxData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageFreshPushCxConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageFreshPushCxWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageFreshPushCxData before).bus
    (fullImageFreshPushCxWorld before.bus.machine.arch),fullImageFreshPushCxWorld before.bus.machine.arch⟩

def fullImageFreshPushCxRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageFreshPushCxDecoded.instruction before.bus.machine
    (fullImageFreshPushCxWritten before) (fullImageFreshPushCxArch before.bus.machine.arch)

def fullImageFreshPushCxReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageFreshPushCxRetired profiles before) before.inputs

/-- PUSH stores actual CX at SS:SP-2, using either one word or two byte cycles. -/
theorem fullImage_fresh_push_cx_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (fresh : before.bus.machine.prefetch.bytes = [])
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x51)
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
      (.ordinary (.instruction (fullImageFreshOpcodeEvents before.bus.machine 0x51)
        (fullImageGcReadEpochEvents (fullImageFreshPushCxBeats before.bus.machine.arch))
        (fullImageFreshPushCxBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageFreshPushCxReturned profiles before)) := by
  let parsed := fullImage_fresh_push_cx_parsed before.bus.machine fresh opcode owner
  have dataGrant : BusControl.grantDecision (fullImageFreshPushCxData before).bus before.inputs.hold = none := by
    simpa [fullImageFreshPushCxData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageFreshPushCxConsumed,fullImageRetFreshConsumed,Prefetch.consume,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImageFreshPushCxData before)
    (inputs := before.inputs) (fullImageFreshPushCxAddress before.bus.machine.arch)
    (before.bus.machine.arch.regs .cx) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageFreshPushCxBeats before.bus.machine.arch))
      (fullImageFreshPushCxBeats before.bus.machine.arch)
      (fullImageFreshPushCxRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageFreshPushCxWritten before)
      (fullImageFreshPushCxArch before.bus.machine.arch) rfl history
      (fullImage_fresh_push_cx_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageFreshPushCxRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_fresh_push_cx_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageFreshPushCxReturned profiles before).bus.machine.prefetch.bytes = (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes ∧
    (fullImageFreshPushCxReturned profiles before).bus.machine.prefetch.nextOffset = (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset ∧
    (fullImageFreshPushCxReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp - 2 ∧
    (fullImageFreshPushCxReturned profiles before).bus.machine.arch.regs .cx = before.bus.machine.arch.regs .cx ∧
    (fullImageFreshPushCxReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageFreshPushCxReturned profiles before).bus.machine.arch.memory = fullImageFreshPushCxWorld before.bus.machine.arch ∧
    (fullImageFreshPushCxReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageFreshPushCxReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_fresh_push_cx_returned_core (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (next : before.bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip)
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x51) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageFreshPushCxReturned profiles before).bus.machine.arch := by
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip) = 0x51 := by
    simpa only [fullImageRetCodeAddress,next] using opcode
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch = 81 :: (SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat :: _ = _
    have zero : before.bus.machine.arch.ip+0 = before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,byte]; rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch) =
      some (.base (.base (.base (.core (.push (.reg .cx))))),1) := by rw [fetched]; rfl
  exact ⟨.base (.base (.base (.core (.push (.reg .cx))))),1,decoded,.base false (.base (.base (.core (.push (.reg .cx))))) 1 before.bus.machine.arch⟩
theorem fullImage_fresh_push_cx_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageFreshPushCxReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageFreshPushCxReturned profiles before).bus.machine.mode = .running ∧
    (fullImageFreshPushCxReturned profiles before).previousReset = before.previousReset ∧
    (fullImageFreshPushCxReturned profiles before).phase = before.phase ∧
    (fullImageFreshPushCxReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageFreshPushCxReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageFreshPushCxReturned profiles before).bus.machine.locked = false ∧
    (fullImageFreshPushCxReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_fresh_push_cx_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageFreshPushCxReturned profiles before).bus.machine.arch.flags
      (fullImageFreshPushCxReturned profiles before).bus.machine.pending (fullImageFreshPushCxReturned profiles before).bus.machine.recognition
      (fullImageFreshPushCxReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageFreshPushCxReturned,InputControl.afterInstruction,fullImageFreshPushCxRetired,ExecutionPhases.retire,fullImageFreshPushCxWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageFreshPushCxData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshPushCxConsumed,fullImageRetFreshConsumed,fullImageFreshPushCxDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageFreshPushCxArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_fresh_push_cx_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageFreshPushCxReturned profiles before).bus (fullImageFreshPushCxReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageFreshPushCxReturned,InputControl.afterInstruction,fullImageFreshPushCxRetired,
    ExecutionPhases.retire,fullImageFreshPushCxWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageFreshPushCxData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshPushCxConsumed,fullImageRetFreshConsumed,
    fullImageFreshPushCxDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

end SlispCompiler.Correctness
