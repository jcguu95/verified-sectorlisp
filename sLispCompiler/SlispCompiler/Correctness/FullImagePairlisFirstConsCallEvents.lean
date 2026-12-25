import SlispCompiler.Correctness.FullImagePairlisFirstConsCallParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePairlisFirstConsCallAddress (before : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (before.segments .ss) (before.regs .sp-2)

def fullImagePairlisFirstConsCallWorld (before : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 before.memory (fullImagePairlisFirstConsCallAddress before) (before.ip+3)

def fullImagePairlisFirstConsCallBeats (before : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImagePairlisFirstConsCallAddress before) (before.ip+3)

def fullImagePairlisFirstConsCallArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.callRelative 0xff8a) 3 before

/-- The saved word is the decoded next IP, derived from length three. -/
theorem fullImage_pairlis_first_cons_call_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 3 fullImagePairlisFirstConsCallDecoded.instruction
      before before.memory (fullImagePairlisFirstConsCallBeats before) (fullImagePairlisFirstConsCallArch before)
      (fullImagePairlisFirstConsCallWorld before) := by
  exact fullImageRam_nearCall_action profiles 0xff8a before

def fullImagePairlisFirstConsCallData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImagePairlisFirstConsCallConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImagePairlisFirstConsCallWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImagePairlisFirstConsCallData before).bus
    (fullImagePairlisFirstConsCallWorld before.bus.machine.arch),fullImagePairlisFirstConsCallWorld before.bus.machine.arch⟩

def fullImagePairlisFirstConsCallRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImagePairlisFirstConsCallDecoded.instruction before.bus.machine
    (fullImagePairlisFirstConsCallWritten before) (fullImagePairlisFirstConsCallArch before.bus.machine.arch)

def fullImagePairlisFirstConsCallReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImagePairlisFirstConsCallRetired profiles before) before.inputs

/-- Real fetch, stack write epochs and CALL retirement share one witness.
No completed history or expected stack word is supplied as an assumption. -/
theorem fullCompile_pairlis_first_cons_call_event_step {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : before.bus.machine.prefetch.bytes = [0xe8]) (next : before.bus.machine.prefetch.nextOffset = 356)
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
      (.ordinary (.instruction (fullImagePairlisFirstConsCallEvents before.bus.machine)
        (fullImageGcReadEpochEvents (fullImagePairlisFirstConsCallBeats before.bus.machine.arch))
        (fullImagePairlisFirstConsCallBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImagePairlisFirstConsCallReturned profiles before)) := by
  let parsed := fullCompile_pairlis_first_cons_call_parsed compiled runtime cs queued next owner
  have dataGrant : BusControl.grantDecision (fullImagePairlisFirstConsCallData before).bus before.inputs.hold = none := by
    simpa [fullImagePairlisFirstConsCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImagePairlisFirstConsCallConsumed,fullImageFreshTwoConsumed,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImagePairlisFirstConsCallData before)
    (inputs := before.inputs) (fullImagePairlisFirstConsCallAddress before.bus.machine.arch)
    (before.bus.machine.arch.ip+3) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImagePairlisFirstConsCallBeats before.bus.machine.arch))
      (fullImagePairlisFirstConsCallBeats before.bus.machine.arch)
      (fullImagePairlisFirstConsCallRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImagePairlisFirstConsCallWritten before)
      (fullImagePairlisFirstConsCallArch before.bus.machine.arch) rfl history
      (fullImage_pairlis_first_cons_call_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImagePairlisFirstConsCallRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_pairlis_first_cons_call_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip+3+0xff8a ∧
    (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+3+0xff8a ∧
    (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-2 ∧
    (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch.memory = fullImagePairlisFirstConsCallWorld before.bus.machine.arch ∧
    (fullImagePairlisFirstConsCallReturned profiles before).world = fullImagePairlisFirstConsCallWorld before.bus.machine.arch ∧
    (fullImagePairlisFirstConsCallReturned profiles before).inputs = before.inputs ∧
    (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullCompile_pairlis_first_cons_call_returned_core {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 355) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch := by
  exact fullImageGcOriginal_core_step (instruction := .callRelative 0xff8a) (length := 3)
    (fullCompile_pairlis_originalWindow compiled runtime (offset := 355) (length := 3) (by decide) (by decide))
    cs entry (by decide) (by decide) (by intro suffix;rfl)


/-- The actual post-CALL stack contains raw358 and both execution cursors
point to raw240; none of these values is an input contract. -/
theorem fullImage_pairlis_first_cons_call_returned_entry (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (entry : before.bus.machine.arch.ip = 355) :
    (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch.ip = 240 ∧
    (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.prefetch.nextOffset = 240 ∧
    SectorLisp.X86.loadWord (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch .ss
      ((fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch.regs .sp) = 358 := by
  refine ⟨?_,?_,?_⟩
  · change before.bus.machine.arch.ip+3+0xff8a = 240
    rw [entry]; rfl
  · change before.bus.machine.arch.ip+3+0xff8a = 240
    rw [entry]; rfl
  · change SectorLisp.X86.read16 (fullImagePairlisFirstConsCallWorld before.bus.machine.arch)
      (fullImagePairlisFirstConsCallAddress before.bus.machine.arch) = 358
    rw [fullImagePairlisFirstConsCallWorld,SectorLisp.X86.write16_at,entry]
    rfl

theorem fullImagePairlisFirstConsCallReturned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.arch.flags
      (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.pending
      (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.recognition
      (fullImagePairlisFirstConsCallReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImagePairlisFirstConsCallReturned,InputControl.afterInstruction,fullImagePairlisFirstConsCallRetired,
      ExecutionPhases.retire,fullImagePairlisFirstConsCallWritten,ExecutionPhases.refreshed,fullImagePairlisFirstConsCallData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisFirstConsCallConsumed,fullImageFreshTwoConsumed,
      fullImagePairlisFirstConsCallDecoded,fullImagePairlisFirstConsCallArch,Retirement.finishData,
      Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      Prefetch.reinitialize,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,OperandBus.refresh,OperandBus.ramPlatform,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImagePairlisFirstConsCallReturned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImagePairlisFirstConsCallReturned profiles before).bus
      (fullImagePairlisFirstConsCallReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImagePairlisFirstConsCallReturned,InputControl.afterInstruction,
    fullImagePairlisFirstConsCallRetired,ExecutionPhases.retire,fullImagePairlisFirstConsCallDecoded,Retirement.finishData,
    Retirement.needsQueueReset,Prefetch.reinitialize,fullImagePairlisFirstConsCallWritten,ExecutionPhases.refreshed,
    fullImagePairlisFirstConsCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisFirstConsCallConsumed,fullImageFreshTwoConsumed,
    OperandBus.refresh,OperandBus.ramPlatform,unlocked] using noGrant

theorem fullImage_pairlis_first_cons_call_returned_control (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.mode = .running ∧
    (fullImagePairlisFirstConsCallReturned profiles before).previousReset = before.previousReset ∧
    (fullImagePairlisFirstConsCallReturned profiles before).phase = before.phase ∧
    (fullImagePairlisFirstConsCallReturned profiles before).bus.cycleActive = (fullImagePairlisFirstConsCallData before).bus.cycleActive ∧
    (fullImagePairlisFirstConsCallReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.locked = false ∧
    (fullImagePairlisFirstConsCallReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


end SlispCompiler.Correctness
