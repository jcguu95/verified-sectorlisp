import SlispCompiler.Correctness.FullImageEvalApplyCallParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageEvalApplyCallAddress (before : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (before.segments .ss) (before.regs .sp-2)

def fullImageEvalApplyCallWorld (before : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 before.memory (fullImageEvalApplyCallAddress before) (before.ip+3)

def fullImageEvalApplyCallBeats (before : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageEvalApplyCallAddress before) (before.ip+3)

def fullImageEvalApplyCallArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.callRelative 0xff96) 3 before

/-- The saved word is the decoded next IP, derived from length three. -/
theorem fullImage_eval_apply_call_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 3 fullImageEvalApplyCallDecoded.instruction
      before before.memory (fullImageEvalApplyCallBeats before) (fullImageEvalApplyCallArch before)
      (fullImageEvalApplyCallWorld before) := by
  exact fullImageRam_nearCall_action profiles 0xff96 before

def fullImageEvalApplyCallData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageEvalApplyCallConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageEvalApplyCallWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageEvalApplyCallData before).bus
    (fullImageEvalApplyCallWorld before.bus.machine.arch),fullImageEvalApplyCallWorld before.bus.machine.arch⟩

def fullImageEvalApplyCallRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageEvalApplyCallDecoded.instruction before.bus.machine
    (fullImageEvalApplyCallWritten before) (fullImageEvalApplyCallArch before.bus.machine.arch)

def fullImageEvalApplyCallReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageEvalApplyCallRetired profiles before) before.inputs

/-- Real fetch, stack write epochs and CALL retirement share one witness.
No completed history or expected stack word is supplied as an assumption. -/
theorem fullCompile_eval_apply_call_event_step {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : before.bus.machine.prefetch.bytes = [0xe8]) (next : before.bus.machine.prefetch.nextOffset = 438)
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
      (.ordinary (.instruction (fullImageEvalApplyCallEvents before.bus.machine)
        (fullImageGcReadEpochEvents (fullImageEvalApplyCallBeats before.bus.machine.arch))
        (fullImageEvalApplyCallBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageEvalApplyCallReturned profiles before)) := by
  let parsed := fullCompile_eval_apply_call_parsed compiled runtime cs queued next owner
  have dataGrant : BusControl.grantDecision (fullImageEvalApplyCallData before).bus before.inputs.hold = none := by
    simpa [fullImageEvalApplyCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageEvalApplyCallConsumed,fullImageFreshTwoConsumed,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImageEvalApplyCallData before)
    (inputs := before.inputs) (fullImageEvalApplyCallAddress before.bus.machine.arch)
    (before.bus.machine.arch.ip+3) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageEvalApplyCallBeats before.bus.machine.arch))
      (fullImageEvalApplyCallBeats before.bus.machine.arch)
      (fullImageEvalApplyCallRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageEvalApplyCallWritten before)
      (fullImageEvalApplyCallArch before.bus.machine.arch) rfl history
      (fullImage_eval_apply_call_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageEvalApplyCallRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_eval_apply_call_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageEvalApplyCallReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImageEvalApplyCallReturned profiles before).bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip+3+0xff96 ∧
    (fullImageEvalApplyCallReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+3+0xff96 ∧
    (fullImageEvalApplyCallReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-2 ∧
    (fullImageEvalApplyCallReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageEvalApplyCallReturned profiles before).bus.machine.arch.memory = fullImageEvalApplyCallWorld before.bus.machine.arch ∧
    (fullImageEvalApplyCallReturned profiles before).world = fullImageEvalApplyCallWorld before.bus.machine.arch ∧
    (fullImageEvalApplyCallReturned profiles before).inputs = before.inputs ∧
    (fullImageEvalApplyCallReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullCompile_eval_apply_call_returned_core {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 437) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageEvalApplyCallReturned profiles before).bus.machine.arch := by
  exact fullImageGcOriginal_core_step (instruction := .callRelative 0xff96) (length := 3)
    (fullCompile_evalApplyPrefix_originalWindow compiled runtime (offset := 437) (length := 3) (by decide) (by decide))
    cs entry (by decide) (by decide) (by intro suffix;rfl)


/-- The actual post-CALL stack contains raw440 and both execution cursors
point to raw334; none of these values is an input contract. -/
theorem fullImage_eval_apply_call_returned_entry (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (entry : before.bus.machine.arch.ip = 437) :
    (fullImageEvalApplyCallReturned profiles before).bus.machine.arch.ip = 334 ∧
    (fullImageEvalApplyCallReturned profiles before).bus.machine.prefetch.nextOffset = 334 ∧
    SectorLisp.X86.loadWord (fullImageEvalApplyCallReturned profiles before).bus.machine.arch .ss
      ((fullImageEvalApplyCallReturned profiles before).bus.machine.arch.regs .sp) = 440 := by
  refine ⟨?_,?_,?_⟩
  · change before.bus.machine.arch.ip+3+0xff96 = 334
    rw [entry]; rfl
  · change before.bus.machine.arch.ip+3+0xff96 = 334
    rw [entry]; rfl
  · change SectorLisp.X86.read16 (fullImageEvalApplyCallWorld before.bus.machine.arch)
      (fullImageEvalApplyCallAddress before.bus.machine.arch) = 440
    rw [fullImageEvalApplyCallWorld,SectorLisp.X86.write16_at,entry]
    rfl

theorem fullImageEvalApplyCallReturned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageEvalApplyCallReturned profiles before).bus.machine.arch.flags
      (fullImageEvalApplyCallReturned profiles before).bus.machine.pending
      (fullImageEvalApplyCallReturned profiles before).bus.machine.recognition
      (fullImageEvalApplyCallReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageEvalApplyCallReturned,InputControl.afterInstruction,fullImageEvalApplyCallRetired,
      ExecutionPhases.retire,fullImageEvalApplyCallWritten,ExecutionPhases.refreshed,fullImageEvalApplyCallData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageEvalApplyCallConsumed,fullImageFreshTwoConsumed,
      fullImageEvalApplyCallDecoded,fullImageEvalApplyCallArch,Retirement.finishData,
      Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      Prefetch.reinitialize,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,OperandBus.refresh,OperandBus.ramPlatform,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageEvalApplyCallReturned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageEvalApplyCallReturned profiles before).bus
      (fullImageEvalApplyCallReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageEvalApplyCallReturned,InputControl.afterInstruction,
    fullImageEvalApplyCallRetired,ExecutionPhases.retire,fullImageEvalApplyCallDecoded,Retirement.finishData,
    Retirement.needsQueueReset,Prefetch.reinitialize,fullImageEvalApplyCallWritten,ExecutionPhases.refreshed,
    fullImageEvalApplyCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageEvalApplyCallConsumed,fullImageFreshTwoConsumed,
    OperandBus.refresh,OperandBus.ramPlatform,unlocked] using noGrant

theorem fullImage_eval_apply_call_returned_control (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageEvalApplyCallReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageEvalApplyCallReturned profiles before).bus.machine.mode = .running ∧
    (fullImageEvalApplyCallReturned profiles before).previousReset = before.previousReset ∧
    (fullImageEvalApplyCallReturned profiles before).phase = before.phase ∧
    (fullImageEvalApplyCallReturned profiles before).bus.cycleActive = (fullImageEvalApplyCallData before).bus.cycleActive ∧
    (fullImageEvalApplyCallReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageEvalApplyCallReturned profiles before).bus.machine.locked = false ∧
    (fullImageEvalApplyCallReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


end SlispCompiler.Correctness
