import SlispCompiler.Correctness.FullImageFreshOpcodeRead
import SlispCompiler.Correctness.FullImageRamWriteWord

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageFreshPushAxDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .push (.reg .ax)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageFreshPushAxConsumed (machine : Machine) : Machine :=
  fullImageRetFreshConsumed machine

def fullImage_fresh_push_ax_parsed (machine : Machine)
    (fresh : machine.prefetch.bytes = [])
    (opcode : machine.arch.memory (fullImageRetCodeAddress machine) = 0x50)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageFreshPushAxConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := fullImageFreshOpcodeEvents machine 0x50
  bytes := [0x50]
  decoded := fullImageFreshPushAxDecoded
  actualParse := rfl
  exhausted := rfl
  read := fullImage_fresh_opcode_read machine 0x50 fresh opcode owner }

def fullImageFreshPushAxArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.push (.reg .ax)) 1 before

def fullImageFreshPushAxAddress (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .ss) (st.regs .sp-2)

def fullImageFreshPushAxWorld (st : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 st.memory (fullImageFreshPushAxAddress st) (st.regs .ax)

def fullImageFreshPushAxBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageFreshPushAxAddress st) (st.regs .ax)

theorem fullImage_fresh_push_ax_action (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageFreshPushAxDecoded.instruction
      st st.memory (fullImageFreshPushAxBeats st) (fullImageFreshPushAxArch st)
      (fullImageFreshPushAxWorld st) := by
  let out := StackBus.afterPush OperandBus.ramPlatform st (fullImageFreshPushAxWorld st)
  have read : OperandBus.Read OperandBus.ramPlatform (SectorLisp.X86.setReg st .sp (st.regs .sp-2))
      (OperandBus.freeze st none (.reg .ax : Operand .word)) (st.regs .ax) st.memory [] st.memory :=
    OperandBus.Read.wordRegister .ax st.memory
  have push : StackBus.PushWord OperandBus.ramPlatform
      (OperandBus.refresh OperandBus.ramPlatform st st.memory) st.memory (st.regs .ax)
      (fullImageFreshPushAxBeats st) out (fullImageFreshPushAxWorld st) :=
    StackBus.PushWord.bus _ _ _ _ _ rfl
      (fullImageRam_writeWord st.memory (fullImageFreshPushAxAddress st) (st.regs .ax))
  have data := StackBus.PushOperand.apply st out st.memory st.memory (fullImageFreshPushAxWorld st)
    (.reg .ax) (st.regs .ax) [] (fullImageFreshPushAxBeats st) read push
  simpa [fullImageFreshPushAxDecoded,fullImageFreshPushAxArch,ExecutionData.advance,ControlFlow.nextIP,
    out,StackBus.afterPush,OperandBus.ramPlatform,OperandBus.refresh,fullImageFreshPushAxWorld,
    fullImageFreshPushAxAddress,SectorLisp.X86.execute,SectorLisp.X86.readOperand,
    SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory] using
    (ExecutionData.Action.push (profiles := profiles) (length := 1) _ _ _ _ _ _ data)

def fullImageFreshPushAxData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageFreshPushAxConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageFreshPushAxWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageFreshPushAxData before).bus
    (fullImageFreshPushAxWorld before.bus.machine.arch),fullImageFreshPushAxWorld before.bus.machine.arch⟩

def fullImageFreshPushAxRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageFreshPushAxDecoded.instruction before.bus.machine
    (fullImageFreshPushAxWritten before) (fullImageFreshPushAxArch before.bus.machine.arch)

def fullImageFreshPushAxReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageFreshPushAxRetired profiles before) before.inputs

/-- PUSH stores actual AX at SS:SP-2, using either one word or two byte cycles. -/
theorem fullImage_fresh_push_ax_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (fresh : before.bus.machine.prefetch.bytes = [])
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x50)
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
      (.ordinary (.instruction (fullImageFreshOpcodeEvents before.bus.machine 0x50)
        (fullImageGcReadEpochEvents (fullImageFreshPushAxBeats before.bus.machine.arch))
        (fullImageFreshPushAxBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageFreshPushAxReturned profiles before)) := by
  let parsed := fullImage_fresh_push_ax_parsed before.bus.machine fresh opcode owner
  have dataGrant : BusControl.grantDecision (fullImageFreshPushAxData before).bus before.inputs.hold = none := by
    simpa [fullImageFreshPushAxData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageFreshPushAxConsumed,fullImageRetFreshConsumed,Prefetch.consume,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImageFreshPushAxData before)
    (inputs := before.inputs) (fullImageFreshPushAxAddress before.bus.machine.arch)
    (before.bus.machine.arch.regs .ax) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageFreshPushAxBeats before.bus.machine.arch))
      (fullImageFreshPushAxBeats before.bus.machine.arch)
      (fullImageFreshPushAxRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageFreshPushAxWritten before)
      (fullImageFreshPushAxArch before.bus.machine.arch) rfl history
      (fullImage_fresh_push_ax_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageFreshPushAxRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_fresh_push_ax_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageFreshPushAxReturned profiles before).bus.machine.prefetch.bytes = (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes ∧
    (fullImageFreshPushAxReturned profiles before).bus.machine.prefetch.nextOffset = (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset ∧
    (fullImageFreshPushAxReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp - 2 ∧
    (fullImageFreshPushAxReturned profiles before).bus.machine.arch.regs .ax = before.bus.machine.arch.regs .ax ∧
    (fullImageFreshPushAxReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageFreshPushAxReturned profiles before).bus.machine.arch.memory = fullImageFreshPushAxWorld before.bus.machine.arch ∧
    (fullImageFreshPushAxReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageFreshPushAxReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_fresh_push_ax_returned_core (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (next : before.bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip)
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = 0x50) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageFreshPushAxReturned profiles before).bus.machine.arch := by
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip) = 0x50 := by
    simpa only [fullImageRetCodeAddress,next] using opcode
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch = 80 :: (SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat :: _ = _
    have zero : before.bus.machine.arch.ip+0 = before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,byte]; rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch) =
      some (.base (.base (.base (.core (.push (.reg .ax))))),1) := by rw [fetched]; rfl
  exact ⟨.base (.base (.base (.core (.push (.reg .ax))))),1,decoded,.base false (.base (.base (.core (.push (.reg .ax))))) 1 before.bus.machine.arch⟩
theorem fullImage_fresh_push_ax_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageFreshPushAxReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageFreshPushAxReturned profiles before).bus.machine.mode = .running ∧
    (fullImageFreshPushAxReturned profiles before).previousReset = before.previousReset ∧
    (fullImageFreshPushAxReturned profiles before).phase = before.phase ∧
    (fullImageFreshPushAxReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageFreshPushAxReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageFreshPushAxReturned profiles before).bus.machine.locked = false ∧
    (fullImageFreshPushAxReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_fresh_push_ax_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageFreshPushAxReturned profiles before).bus.machine.arch.flags
      (fullImageFreshPushAxReturned profiles before).bus.machine.pending (fullImageFreshPushAxReturned profiles before).bus.machine.recognition
      (fullImageFreshPushAxReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageFreshPushAxReturned,InputControl.afterInstruction,fullImageFreshPushAxRetired,ExecutionPhases.retire,fullImageFreshPushAxWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageFreshPushAxData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshPushAxConsumed,fullImageRetFreshConsumed,fullImageFreshPushAxDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageFreshPushAxArch,SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_fresh_push_ax_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageFreshPushAxReturned profiles before).bus (fullImageFreshPushAxReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageFreshPushAxReturned,InputControl.afterInstruction,fullImageFreshPushAxRetired,
    ExecutionPhases.retire,fullImageFreshPushAxWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageFreshPushAxData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageFreshPushAxConsumed,fullImageRetFreshConsumed,
    fullImageFreshPushAxDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_fresh_push_ax_event_step
#print axioms SlispCompiler.Correctness.fullImage_fresh_push_ax_returned_core
