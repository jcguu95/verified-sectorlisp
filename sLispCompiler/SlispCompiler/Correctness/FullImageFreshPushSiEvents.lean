import SlispCompiler.Correctness.FullImageFreshOpcodeRead
import SlispCompiler.Correctness.FullImageRamWriteWord

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageFreshPushSiDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .push (.reg .si)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageFreshPushSiConsumed (machine : Machine) : Machine :=
  fullImageRetFreshConsumed machine

def fullImage_fresh_push_si_parsed (machine : Machine)
    (fresh : machine.prefetch.bytes = [])
    (opcode : machine.arch.memory (fullImageRetCodeAddress machine) = 0x56)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageFreshPushSiConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := fullImageFreshOpcodeEvents machine 0x56
  bytes := [0x56]
  decoded := fullImageFreshPushSiDecoded
  actualParse := rfl
  exhausted := rfl
  read := fullImage_fresh_opcode_read machine 0x56 fresh opcode owner }

def fullImageFreshPushSiArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.push (.reg .si)) 1 before

def fullImageFreshPushSiAddress (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .ss) (st.regs .sp-2)

def fullImageFreshPushSiWorld (st : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 st.memory (fullImageFreshPushSiAddress st) (st.regs .si)

def fullImageFreshPushSiBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageFreshPushSiAddress st) (st.regs .si)

theorem fullImage_fresh_push_si_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageFreshPushSiDecoded.instruction
      st st.memory (fullImageFreshPushSiBeats st) (fullImageFreshPushSiArch st)
      (fullImageFreshPushSiWorld st) := by
  let out := StackBus.afterPush OperandBus.ramPlatform st (fullImageFreshPushSiWorld st)
  have read : OperandBus.Read OperandBus.ramPlatform (SectorLisp.X86.setReg st .sp (st.regs .sp-2))
      (OperandBus.freeze st none (.reg .si : Operand .word)) (st.regs .si) st.memory [] st.memory :=
    OperandBus.Read.wordRegister .si st.memory
  have push : StackBus.PushWord OperandBus.ramPlatform
      (OperandBus.refresh OperandBus.ramPlatform st st.memory) st.memory (st.regs .si)
      (fullImageFreshPushSiBeats st) out (fullImageFreshPushSiWorld st) :=
    StackBus.PushWord.bus _ _ _ _ _ rfl
      (fullImageRam_writeWord st.memory (fullImageFreshPushSiAddress st) (st.regs .si))
  have data := StackBus.PushOperand.apply st out st.memory st.memory (fullImageFreshPushSiWorld st)
    (.reg .si) (st.regs .si) [] (fullImageFreshPushSiBeats st) read push
  simpa [fullImageFreshPushSiDecoded,fullImageFreshPushSiArch,ExecutionData.advance,ControlFlow.nextIP,
    out,StackBus.afterPush,OperandBus.ramPlatform,OperandBus.refresh,fullImageFreshPushSiWorld,
    fullImageFreshPushSiAddress,SectorLisp.X86.execute,SectorLisp.X86.readOperand,
    SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory] using
    (ExecutionData.Action.push (profiles := profiles) (length := 1) _ _ _ _ _ _ data)

def fullImageFreshPushSiData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageFreshPushSiConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageFreshPushSiWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageFreshPushSiData before).bus
    (fullImageFreshPushSiWorld before.bus.machine.arch),fullImageFreshPushSiWorld before.bus.machine.arch⟩

def fullImageFreshPushSiRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageFreshPushSiDecoded.instruction before.bus.machine
    (fullImageFreshPushSiWritten before) (fullImageFreshPushSiArch before.bus.machine.arch)

def fullImageFreshPushSiReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageFreshPushSiRetired profiles before) before.inputs

/-- PUSH stores actual SI at SS:SP-2, using either one word or two byte cycles. -/
theorem fullImage_fresh_push_si_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (fresh : before.bus.machine.prefetch.bytes = [])
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x56)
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
      (.ordinary (.instruction (fullImageFreshOpcodeEvents before.bus.machine 0x56)
        (fullImageGcReadEpochEvents (fullImageFreshPushSiBeats before.bus.machine.arch))
        (fullImageFreshPushSiBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageFreshPushSiReturned profiles before)) := by
  let parsed := fullImage_fresh_push_si_parsed before.bus.machine fresh opcode owner
  have dataGrant : BusControl.grantDecision (fullImageFreshPushSiData before).bus before.inputs.hold = none := by
    simpa [fullImageFreshPushSiData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageFreshPushSiConsumed,fullImageRetFreshConsumed,Prefetch.consume,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImageFreshPushSiData before)
    (inputs := before.inputs) (fullImageFreshPushSiAddress before.bus.machine.arch)
    (before.bus.machine.arch.regs .si) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageFreshPushSiBeats before.bus.machine.arch))
      (fullImageFreshPushSiBeats before.bus.machine.arch)
      (fullImageFreshPushSiRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageFreshPushSiWritten before)
      (fullImageFreshPushSiArch before.bus.machine.arch) rfl history
      (fullImage_fresh_push_si_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageFreshPushSiRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_fresh_push_si_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageFreshPushSiReturned profiles before).bus.machine.prefetch.bytes = (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes ∧
    (fullImageFreshPushSiReturned profiles before).bus.machine.prefetch.nextOffset = (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset ∧
    (fullImageFreshPushSiReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp - 2 ∧
    (fullImageFreshPushSiReturned profiles before).bus.machine.arch.regs .si = before.bus.machine.arch.regs .si ∧
    (fullImageFreshPushSiReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageFreshPushSiReturned profiles before).bus.machine.arch.memory = fullImageFreshPushSiWorld before.bus.machine.arch ∧
    (fullImageFreshPushSiReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageFreshPushSiReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_fresh_push_si_returned_core (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (next : before.bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip)
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x56) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageFreshPushSiReturned profiles before).bus.machine.arch := by
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip) = 0x56 := by
    simpa only [fullImageRetCodeAddress,next] using opcode
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch = 86 :: (SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat :: _ = _
    have zero : before.bus.machine.arch.ip+0 = before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,byte]; rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch) =
      some (.base (.base (.base (.core (.push (.reg .si))))),1) := by rw [fetched]; rfl
  exact ⟨.base (.base (.base (.core (.push (.reg .si))))),1,decoded,.base false (.base (.base (.core (.push (.reg .si))))) 1 before.bus.machine.arch⟩
theorem fullImage_fresh_push_si_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageFreshPushSiReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageFreshPushSiReturned profiles before).bus.machine.mode = .running ∧
    (fullImageFreshPushSiReturned profiles before).previousReset = before.previousReset ∧
    (fullImageFreshPushSiReturned profiles before).phase = before.phase ∧
    (fullImageFreshPushSiReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageFreshPushSiReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageFreshPushSiReturned profiles before).bus.machine.locked = false ∧
    (fullImageFreshPushSiReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_fresh_push_si_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageFreshPushSiReturned profiles before).bus.machine.arch.flags
      (fullImageFreshPushSiReturned profiles before).bus.machine.pending (fullImageFreshPushSiReturned profiles before).bus.machine.recognition
      (fullImageFreshPushSiReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageFreshPushSiReturned,InputControl.afterInstruction,fullImageFreshPushSiRetired,ExecutionPhases.retire,fullImageFreshPushSiWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageFreshPushSiData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshPushSiConsumed,fullImageRetFreshConsumed,fullImageFreshPushSiDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageFreshPushSiArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_fresh_push_si_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageFreshPushSiReturned profiles before).bus (fullImageFreshPushSiReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageFreshPushSiReturned,InputControl.afterInstruction,fullImageFreshPushSiRetired,
    ExecutionPhases.retire,fullImageFreshPushSiWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageFreshPushSiData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshPushSiConsumed,fullImageRetFreshConsumed,
    fullImageFreshPushSiDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

end SlispCompiler.Correctness
