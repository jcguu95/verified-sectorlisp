import SlispCompiler.Correctness.FullImageNativeEventReady
import SlispCompiler.Correctness.FullImageGcPopEventBridge
import SlispCompiler.Correctness.FullImageFreshPopSiEvents
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000
def fullImageKeyboardPopDsDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .popSegment .ds
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageKeyboardPopDsConsumed (machine : Machine) : Machine :=
  Prefetch.consume machine [] .firstByte

def fullImage_keyboard_pop_ds_parsed (machine : Machine) (queued : machine.prefetch.bytes = [0x1f]) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageKeyboardPopDsConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := [.consumed true 0x1f]
  bytes := [0x1f]
  decoded := fullImageKeyboardPopDsDecoded
  actualParse := rfl
  exhausted := rfl
  read := PrefetchBus.ReadBytes.consume true machine _ _ _ 0x1f [] [] [] queued
    (PrefetchBus.ReadBytes.done false _ _) }

def fullImageKeyboardPopDsArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.RuntimeCore.execute false (.popSegment .ds) 1 before

theorem fullImage_keyboard_pop_ds_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageKeyboardPopDsDecoded.instruction
      before before.memory (fullImageGcStackReadBeats before) (fullImageKeyboardPopDsArch before) before.memory := by
  let popped := StackBus.afterPop OperandBus.ramPlatform before before.memory
  have pop : StackBus.PopWord OperandBus.ramPlatform before before.memory (fullImageGcStackWord before)
      (fullImageGcStackReadBeats before) popped before.memory :=
    StackBus.PopWord.bus before before.memory before.memory (fullImageGcStackWord before)
      (fullImageGcStackReadBeats before) rfl (fullImageGcStack_readWord before)
  have data := StackBus.PopSegment.apply before popped before.memory before.memory .ds
    (fullImageGcStackWord before) (fullImageGcStackReadBeats before) (by decide) pop
  simpa [popped,fullImageGcStackAddress,fullImageKeyboardPopDsDecoded,ControlFlow.nextIP,fullImageGcStackWord,fullImageKeyboardPopDsArch,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.RuntimeCore.popSegmentData,
    StackBus.afterPop,RegisterTransfer.movToSegmentData,OperandBus.refresh,OperandBus.ramPlatform,ExecutionData.advance,
    SectorLisp.X86.setReg,SectorLisp.X86.setIp,SectorLisp.X86.loadWord] using
    (ExecutionData.Action.popSegment (profiles:=profiles) (selected:=none) (length:=1) _ _ _ _ _ _ data)

def fullImageKeyboardPopDsData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageKeyboardPopDsConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageKeyboardPopDsRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageKeyboardPopDsDecoded.instruction before.bus.machine
    (fullImageKeyboardPopDsData before) (fullImageKeyboardPopDsArch before.bus.machine.arch)

def fullImageKeyboardPopDsReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageKeyboardPopDsRetired profiles before) before.inputs

/-- Actual queued POP DS reads SS:oldSP and loads that word with a recognition shadow.
Aided by Muse Spark and Codex. -/
theorem fullImage_keyboard_pop_ds_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (queued : before.bus.machine.prefetch.bytes = [0x1f])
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
      (.ordinary (.instruction [.consumed true 0x1f]
        (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
        (fullImageGcStackReadBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageKeyboardPopDsReturned profiles before)) := by
  let parsed := fullImage_keyboard_pop_ds_parsed before.bus.machine queued
  have dataGrant : BusControl.grantDecision (fullImageKeyboardPopDsData before).bus before.inputs.hold = none := by
    simpa [fullImageKeyboardPopDsData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageKeyboardPopDsConsumed,Prefetch.consume,BusControl.grantDecision] using noGrant
  have history := fullImageGcStack_read_epoch (before := fullImageKeyboardPopDsData before)
    (inputs := before.inputs) rfl noReset owner idle dataGrant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
      (fullImageGcStackReadBeats before.bus.machine.arch)
      (fullImageKeyboardPopDsRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageKeyboardPopDsData before)
      (fullImageKeyboardPopDsArch before.bus.machine.arch) rfl history
      (fullImage_keyboard_pop_ds_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageKeyboardPopDsRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_keyboard_pop_ds_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageKeyboardPopDsReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImageKeyboardPopDsReturned profiles before).bus.machine.prefetch.nextOffset = before.bus.machine.prefetch.nextOffset ∧
    (fullImageKeyboardPopDsReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp + 2 ∧
    (fullImageKeyboardPopDsReturned profiles before).bus.machine.arch.segments .ds = fullImageGcStackWord before.bus.machine.arch ∧
    (∀ segment,segment≠.ds → (fullImageKeyboardPopDsReturned profiles before).bus.machine.arch.segments segment=before.bus.machine.arch.segments segment) ∧
    (fullImageKeyboardPopDsReturned profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageKeyboardPopDsReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageKeyboardPopDsReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 1 :=
  ⟨rfl,rfl,rfl,rfl,fun segment apart => by
    change (if segment=.ds then _ else before.bus.machine.arch.segments segment)=_
    rw [ite_eq_right apart],rfl,rfl,rfl⟩

theorem fullImage_keyboard_pop_ds_returned_control (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageKeyboardPopDsReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageKeyboardPopDsReturned profiles before).bus.machine.mode = .running ∧
    (fullImageKeyboardPopDsReturned profiles before).previousReset = before.previousReset ∧
    (fullImageKeyboardPopDsReturned profiles before).phase = before.phase ∧
    (fullImageKeyboardPopDsReturned profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageKeyboardPopDsReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageKeyboardPopDsReturned profiles before).bus.machine.locked = false ∧
    (fullImageKeyboardPopDsReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_keyboard_pop_ds_returned_decision (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageKeyboardPopDsReturned profiles before).bus.machine.arch.flags
      (fullImageKeyboardPopDsReturned profiles before).bus.machine.pending (fullImageKeyboardPopDsReturned profiles before).bus.machine.recognition
      (fullImageKeyboardPopDsReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageKeyboardPopDsReturned,InputControl.afterInstruction,fullImageKeyboardPopDsRetired,ExecutionPhases.retire,fullImageKeyboardPopDsData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageKeyboardPopDsConsumed,Prefetch.consume,fullImageKeyboardPopDsDecoded,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      fullImageKeyboardPopDsArch,SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.RuntimeCore.popSegmentData,SectorLisp.X86.setIp,SectorLisp.X86.setReg,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImage_keyboard_pop_ds_returned_noGrant (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageKeyboardPopDsReturned profiles before).bus (fullImageKeyboardPopDsReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageKeyboardPopDsReturned,InputControl.afterInstruction,fullImageKeyboardPopDsRetired,
    ExecutionPhases.retire,fullImageKeyboardPopDsData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageKeyboardPopDsConsumed,Prefetch.consume,
    fullImageKeyboardPopDsDecoded,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant

theorem fullImage_keyboard_pop_ds_returned_ready (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageKeyboardPopDsReturned profiles before) := by
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi⟩ := fullImage_keyboard_pop_ds_returned_control profiles before
  obtain ⟨_,_,_,_,_,_,flags,_⟩ := fullImage_keyboard_pop_ds_returned_frame profiles before
  exact ⟨rfl,rfl,owner.trans pre.owner,running,pre.noReset,reset.trans pre.previousReset,phase.trans pre.boundary,
    idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,nmi.trans pre.noNmi,pre.noIntr,
    (congrArg (fun f : Flags => f.trap) flags).trans pre.noTrap,
    fullImage_keyboard_pop_ds_returned_noGrant profiles before pre.unlocked pre.noGrant,
    fullImage_keyboard_pop_ds_returned_decision profiles before pre.noNmi pre.noIntr pre.noTrap⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_keyboard_pop_ds_action
#print axioms SlispCompiler.Correctness.fullImage_keyboard_pop_ds_event_step
#print axioms SlispCompiler.Correctness.fullImage_keyboard_pop_ds_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_keyboard_pop_ds_returned_control
#print axioms SlispCompiler.Correctness.fullImage_keyboard_pop_ds_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_keyboard_pop_ds_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_keyboard_pop_ds_returned_ready
