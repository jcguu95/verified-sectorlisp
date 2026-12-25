import SlispCompiler.Correctness.FullImageFreshOpcodeRead
import SlispCompiler.Correctness.FullImageRamWriteWord

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

/- Actual segment PUSH bus actions, for DS and CS in the keyboard handler.
Aided by Muse Spark and Codex. -/
def fullImageKeyboardPushSegmentOpcode (segment : SectorLisp.X86.Segment) : Byte :=
  match segment with | .es => 0x06 | .cs => 0x0e | .ss => 0x16 | .ds => 0x1e

def fullImageKeyboardPushSegmentDecoded (segment : SectorLisp.X86.Segment) : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .pushSegment segment
  formValid := by cases segment <;> trivial
  length := 1
  remaining := [] }

def fullImageKeyboardPushSegmentConsumed (_segment : SectorLisp.X86.Segment) (machine : Machine) : Machine :=
  fullImageRetFreshConsumed machine

def fullImage_keyboard_push_segment_parsed (segment : SectorLisp.X86.Segment) (machine : Machine)
    (fresh : machine.prefetch.bytes = [])
    (opcode : machine.arch.memory (fullImageRetCodeAddress machine) = (fullImageKeyboardPushSegmentOpcode segment))
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageKeyboardPushSegmentConsumed segment machine)
      machine.arch.memory machine.arch.memory := {
  events := fullImageFreshOpcodeEvents machine (fullImageKeyboardPushSegmentOpcode segment)
  bytes := [(fullImageKeyboardPushSegmentOpcode segment)]
  decoded := fullImageKeyboardPushSegmentDecoded segment
  actualParse := by cases segment <;> rfl
  exhausted := rfl
  read := fullImage_fresh_opcode_read machine (fullImageKeyboardPushSegmentOpcode segment) fresh opcode owner }

def fullImageKeyboardPushSegmentArch (segment : SectorLisp.X86.Segment) (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.RuntimeCore.execute false (.pushSegment segment) 1 before

def fullImageKeyboardPushSegmentAddress (_segment : SectorLisp.X86.Segment) (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .ss) (st.regs .sp-2)

def fullImageKeyboardPushSegmentWorld (segment : SectorLisp.X86.Segment) (st : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 st.memory (fullImageKeyboardPushSegmentAddress segment st) (st.segments segment)

def fullImageKeyboardPushSegmentBeats (segment : SectorLisp.X86.Segment) (st : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageKeyboardPushSegmentAddress segment st) (st.segments segment)

theorem fullImage_keyboard_push_segment_action (segment : SectorLisp.X86.Segment) (profiles : ExecutionData.Profiles) (st : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 (fullImageKeyboardPushSegmentDecoded segment).instruction
      st st.memory (fullImageKeyboardPushSegmentBeats segment st) (fullImageKeyboardPushSegmentArch segment st)
      (fullImageKeyboardPushSegmentWorld segment st) := by
  let out := StackBus.afterPush OperandBus.ramPlatform st (fullImageKeyboardPushSegmentWorld segment st)
  have push : StackBus.PushWord OperandBus.ramPlatform st st.memory (st.segments segment)
      (fullImageKeyboardPushSegmentBeats segment st) out (fullImageKeyboardPushSegmentWorld segment st) :=
    StackBus.PushWord.bus _ _ _ _ _ rfl
      (fullImageRam_writeWord st.memory (fullImageKeyboardPushSegmentAddress segment st) (st.segments segment))
  have data := StackBus.PushSegment.apply st out st.memory (fullImageKeyboardPushSegmentWorld segment st)
    segment (fullImageKeyboardPushSegmentBeats segment st) push
  simpa [fullImageKeyboardPushSegmentDecoded,fullImageKeyboardPushSegmentArch,ExecutionData.advance,ControlFlow.nextIP,
    out,StackBus.afterPush,OperandBus.ramPlatform,OperandBus.refresh,fullImageKeyboardPushSegmentWorld,
    fullImageKeyboardPushSegmentAddress,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.RuntimeCore.pushSegmentData,
    SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory] using
    (ExecutionData.Action.pushSegment (profiles := profiles) (length := 1) _ _ _ _ _ _ data)

def fullImageKeyboardPushSegmentData (segment : SectorLisp.X86.Segment) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageKeyboardPushSegmentConsumed segment before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageKeyboardPushSegmentWritten (segment : SectorLisp.X86.Segment) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageKeyboardPushSegmentData segment before).bus
    (fullImageKeyboardPushSegmentWorld segment before.bus.machine.arch),fullImageKeyboardPushSegmentWorld segment before.bus.machine.arch⟩

def fullImageKeyboardPushSegmentRetired (segment : SectorLisp.X86.Segment) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageKeyboardPushSegmentDecoded segment).instruction before.bus.machine
    (fullImageKeyboardPushSegmentWritten segment before) (fullImageKeyboardPushSegmentArch segment before.bus.machine.arch)

def fullImageKeyboardPushSegmentReturned (segment : SectorLisp.X86.Segment) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageKeyboardPushSegmentRetired segment profiles before) before.inputs

/-- PUSH stores the actual original segment word at SS:SP-2, with either word alignment. -/
theorem fullImage_keyboard_push_segment_event_step (segment : SectorLisp.X86.Segment)
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (fresh : before.bus.machine.prefetch.bytes = [])
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = (fullImageKeyboardPushSegmentOpcode segment))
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
      (.ordinary (.instruction (fullImageFreshOpcodeEvents before.bus.machine (fullImageKeyboardPushSegmentOpcode segment))
        (fullImageGcReadEpochEvents (fullImageKeyboardPushSegmentBeats segment before.bus.machine.arch))
        (fullImageKeyboardPushSegmentBeats segment before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageKeyboardPushSegmentReturned segment profiles before)) := by
  let parsed := fullImage_keyboard_push_segment_parsed segment before.bus.machine fresh opcode owner
  have dataGrant : BusControl.grantDecision (fullImageKeyboardPushSegmentData segment before).bus before.inputs.hold = none := by
    simpa [fullImageKeyboardPushSegmentData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageKeyboardPushSegmentConsumed,fullImageRetFreshConsumed,Prefetch.consume,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImageKeyboardPushSegmentData segment before)
    (inputs := before.inputs) (fullImageKeyboardPushSegmentAddress segment before.bus.machine.arch)
    (before.bus.machine.arch.segments segment) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageKeyboardPushSegmentBeats segment before.bus.machine.arch))
      (fullImageKeyboardPushSegmentBeats segment before.bus.machine.arch)
      (fullImageKeyboardPushSegmentRetired segment profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageKeyboardPushSegmentWritten segment before)
      (fullImageKeyboardPushSegmentArch segment before.bus.machine.arch) rfl history
      (fullImage_keyboard_push_segment_action segment profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageKeyboardPushSegmentRetired segment profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_keyboard_push_segment_returned_frame (segment : SectorLisp.X86.Segment) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageKeyboardPushSegmentReturned segment profiles before).bus.machine.prefetch.bytes = (fullImageRetFreshConsumed before.bus.machine).prefetch.bytes ∧
    (fullImageKeyboardPushSegmentReturned segment profiles before).bus.machine.prefetch.nextOffset = (fullImageRetFreshConsumed before.bus.machine).prefetch.nextOffset ∧
    (fullImageKeyboardPushSegmentReturned segment profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp - 2 ∧
    (fullImageKeyboardPushSegmentReturned segment profiles before).bus.machine.arch.regs .di = before.bus.machine.arch.regs .di ∧
    (fullImageKeyboardPushSegmentReturned segment profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageKeyboardPushSegmentReturned segment profiles before).bus.machine.arch.memory = fullImageKeyboardPushSegmentWorld segment before.bus.machine.arch ∧
    (fullImageKeyboardPushSegmentReturned segment profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageKeyboardPushSegmentReturned segment profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 1 :=
  by cases segment <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_keyboard_push_segment_returned_core (segment : SectorLisp.X86.Segment) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (next : before.bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip)
    (opcode : before.bus.machine.arch.memory (fullImageRetCodeAddress before.bus.machine) = (fullImageKeyboardPushSegmentOpcode segment)) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageKeyboardPushSegmentReturned segment profiles before).bus.machine.arch := by
  have byte : before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) before.bus.machine.arch.ip) = (fullImageKeyboardPushSegmentOpcode segment) := by
    simpa only [fullImageRetCodeAddress,next] using opcode
  have fetched : SectorLisp.X86.fetch before.bus.machine.arch = (fullImageKeyboardPushSegmentOpcode segment).toNat :: (SectorLisp.X86.fetch before.bus.machine.arch).drop 1 := by
    change (before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (before.bus.machine.arch.ip+0))).toNat :: _ = _
    have zero : before.bus.machine.arch.ip+0 = before.bus.machine.arch.ip := BitVec.add_zero _
    rw [zero,byte]; rfl
  have decoded : SectorLisp.X86.ArchitectureCore.decode (SectorLisp.X86.fetch before.bus.machine.arch) =
      some (.base (.pushSegment segment),1) := by rw [fetched];cases segment <;> rfl
  exact ⟨.base (.pushSegment segment),1,decoded,.base false (.pushSegment segment) 1 before.bus.machine.arch⟩

theorem fullImage_keyboard_push_segment_returned_control (segment : SectorLisp.X86.Segment) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageKeyboardPushSegmentReturned segment profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageKeyboardPushSegmentReturned segment profiles before).bus.machine.mode = .running ∧
    (fullImageKeyboardPushSegmentReturned segment profiles before).previousReset = before.previousReset ∧
    (fullImageKeyboardPushSegmentReturned segment profiles before).phase = before.phase ∧
    (fullImageKeyboardPushSegmentReturned segment profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageKeyboardPushSegmentReturned segment profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageKeyboardPushSegmentReturned segment profiles before).bus.machine.locked = false ∧
    (fullImageKeyboardPushSegmentReturned segment profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := by cases segment <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_keyboard_push_segment_returned_decision (segment : SectorLisp.X86.Segment) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageKeyboardPushSegmentReturned segment profiles before).bus.machine.arch.flags
      (fullImageKeyboardPushSegmentReturned segment profiles before).bus.machine.pending (fullImageKeyboardPushSegmentReturned segment profiles before).bus.machine.recognition
      (fullImageKeyboardPushSegmentReturned segment profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageKeyboardPushSegmentReturned,InputControl.afterInstruction,fullImageKeyboardPushSegmentRetired,ExecutionPhases.retire,fullImageKeyboardPushSegmentWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageKeyboardPushSegmentData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageKeyboardPushSegmentConsumed,fullImageRetFreshConsumed,fullImageKeyboardPushSegmentDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageKeyboardPushSegmentArch,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.RuntimeCore.pushSegmentData,SectorLisp.X86.setIp,SectorLisp.X86.setReg,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_keyboard_push_segment_returned_noGrant (segment : SectorLisp.X86.Segment) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageKeyboardPushSegmentReturned segment profiles before).bus (fullImageKeyboardPushSegmentReturned segment profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageKeyboardPushSegmentReturned,InputControl.afterInstruction,fullImageKeyboardPushSegmentRetired,
    ExecutionPhases.retire,fullImageKeyboardPushSegmentWritten,ExecutionPhases.refreshed,OperandBus.refresh,OperandBus.ramPlatform,fullImageKeyboardPushSegmentData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageKeyboardPushSegmentConsumed,fullImageRetFreshConsumed,
    fullImageKeyboardPushSegmentDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_push_segment_action
#print axioms SlispCompiler.Correctness.fullImage_keyboard_push_segment_event_step
#print axioms SlispCompiler.Correctness.fullImage_keyboard_push_segment_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_keyboard_push_segment_returned_core
#print axioms SlispCompiler.Correctness.fullImage_keyboard_push_segment_returned_control
#print axioms SlispCompiler.Correctness.fullImage_keyboard_push_segment_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_keyboard_push_segment_returned_noGrant
