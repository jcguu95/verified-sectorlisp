import SlispCompiler.Correctness.FullImageGcStackRead

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcPopDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .pop (.reg .dx)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageGcPopConsumed (machine : Machine) : Machine :=
  Prefetch.consume machine [] .firstByte

def fullImageGc_pop_parsed (machine : Machine) (queued : machine.prefetch.bytes = [0x5a]) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcPopConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := [.consumed true 0x5a]
  bytes := [0x5a]
  decoded := fullImageGcPopDecoded
  actualParse := rfl
  exhausted := rfl
  read := PrefetchBus.ReadBytes.consume true machine _ _ _ 0x5a [] [] [] queued
    (PrefetchBus.ReadBytes.done false _ _) }

def fullImageGcPopArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.pop .dx) 1 before

theorem fullImageGc_pop_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1 fullImageGcPopDecoded.instruction
      before before.memory (fullImageGcStackReadBeats before) (fullImageGcPopArch before) before.memory := by
  let popped := StackBus.afterPop OperandBus.ramPlatform before before.memory
  let written := SectorLisp.X86.setReg popped .dx (fullImageGcStackWord before)
  have pop : StackBus.PopWord OperandBus.ramPlatform before before.memory (fullImageGcStackWord before)
      (fullImageGcStackReadBeats before) popped before.memory :=
    StackBus.PopWord.bus before before.memory before.memory (fullImageGcStackWord before)
    (fullImageGcStackReadBeats before) rfl (fullImageGcStack_readWord before)
  have data : StackBus.PopOperand OperandBus.ramPlatform none profiles.popSp before before.memory
      (.reg .dx) (fullImageGcStackReadBeats before)
      (StackBus.finishPopOperand profiles.popSp (.reg .dx) written) before.memory := by
    simpa only [List.append_nil] using
      (StackBus.PopOperand.apply (selected := none) (policy := profiles.popSp)
      before popped written before.memory before.memory before.memory
      (.reg .dx) (fullImageGcStackWord before) (fullImageGcStackReadBeats before) [] pop
      (OperandBus.Write.wordRegister .dx (fullImageGcStackWord before) before.memory))
  have finish : StackBus.finishPopOperand profiles.popSp (.reg .dx) written = written := by
    cases policy : profiles.popSp <;> simp [StackBus.finishPopOperand,policy]
  rw [finish] at data
  exact ExecutionData.Action.pop _ _ _ _ _ _ data

def fullImageGcPopData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageGcPopConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageGcPopRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageGcPopDecoded.instruction before.bus.machine
    (fullImageGcPopData before) (fullImageGcPopArch before.bus.machine.arch)

def fullImageGcPopReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageGcPopRetired profiles before) before.inputs

/-- POP reads the actual SS:oldSP in one word cycle or two byte cycles.
Both source-authority POP-SP policies agree for the real DX destination. -/
theorem fullImageGc_pop_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (queued : before.bus.machine.prefetch.bytes = [0x5a])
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
      (.ordinary (.instruction [.consumed true 0x5a]
        (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
        (fullImageGcStackReadBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageGcPopReturned profiles before)) := by
  let parsed := fullImageGc_pop_parsed before.bus.machine queued
  have dataGrant : BusControl.grantDecision (fullImageGcPopData before).bus before.inputs.hold = none := by
    simpa [fullImageGcPopData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageGcPopConsumed,Prefetch.consume,BusControl.grantDecision] using noGrant
  have history := fullImageGcStack_read_epoch (before := fullImageGcPopData before)
    (inputs := before.inputs) rfl noReset owner idle dataGrant rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageGcStackReadBeats before.bus.machine.arch))
      (fullImageGcStackReadBeats before.bus.machine.arch)
      (fullImageGcPopRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageGcPopData before)
      (fullImageGcPopArch before.bus.machine.arch) rfl history
      (fullImageGc_pop_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageGcPopRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImageGc_pop_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageGcPopReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImageGcPopReturned profiles before).bus.machine.prefetch.nextOffset = before.bus.machine.prefetch.nextOffset ∧
    (fullImageGcPopReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp + 2 ∧
    (fullImageGcPopReturned profiles before).bus.machine.arch.regs .dx = fullImageGcStackWord before.bus.machine.arch ∧
    (fullImageGcPopReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageGcPopReturned profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageGcPopReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageGcPopReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullCompile_gc_pop_returned_core {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 467) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcPopReturned profiles before).bus.machine.arch := by
  have loaded := (fullCompile_gcCall_originalWindow compiled runtime
    (offset := 465) (by decide) (by decide)).subwindow (skip := 2) (kept := 1) (by decide)
  exact fullImageGcOriginal_core_step loaded cs entry (by decide) (by decide)
    (by intro suffix; cases suffix <;> rfl)

end SlispCompiler.Correctness
