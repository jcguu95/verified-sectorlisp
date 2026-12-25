import SlispCompiler.Correctness.FullImageGcFinishCallParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcFinishCallAddress (before : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (before.segments .ss) (before.regs .sp-2)

def fullImageGcFinishCallWorld (before : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 before.memory (fullImageGcFinishCallAddress before) (before.ip+3)

def fullImageGcFinishCallBeats (before : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageGcFinishCallAddress before) (before.ip+3)

def fullImageGcFinishCallArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.callRelative 0xffac) 3 before

/-- The saved word is the decoded next IP, derived from length three. -/
theorem fullImageGc_finish_call_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 3 fullImageGcFinishCallDecoded.instruction
      before before.memory (fullImageGcFinishCallBeats before) (fullImageGcFinishCallArch before)
      (fullImageGcFinishCallWorld before) := by
  exact fullImageRam_nearCall_action profiles 0xffac before

def fullImageGcFinishCallData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageGcFinishCallConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageGcFinishCallWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageGcFinishCallData before).bus
    (fullImageGcFinishCallWorld before.bus.machine.arch),fullImageGcFinishCallWorld before.bus.machine.arch⟩

def fullImageGcFinishCallRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageGcFinishCallDecoded.instruction before.bus.machine
    (fullImageGcFinishCallWritten before) (fullImageGcFinishCallArch before.bus.machine.arch)

def fullImageGcFinishCallReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageGcFinishCallRetired profiles before) before.inputs

/-- Real fetch, stack write epochs and CALL retirement share one witness.
No completed history or expected stack word is supplied as an assumption. -/
theorem fullCompile_gc_finish_call_event_step {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : before.bus.machine.prefetch.bytes = [0xe8]) (next : before.bus.machine.prefetch.nextOffset = 322)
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
      (.ordinary (.instruction (fullImageGcFinishCallEvents before.bus.machine)
        (fullImageGcReadEpochEvents (fullImageGcFinishCallBeats before.bus.machine.arch))
        (fullImageGcFinishCallBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageGcFinishCallReturned profiles before)) := by
  let parsed := fullCompile_gc_finish_call_parsed compiled runtime cs queued next owner
  have dataGrant : BusControl.grantDecision (fullImageGcFinishCallData before).bus before.inputs.hold = none := by
    simpa [fullImageGcFinishCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageGcFinishCallConsumed,fullImageFreshTwoConsumed,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImageGcFinishCallData before)
    (inputs := before.inputs) (fullImageGcFinishCallAddress before.bus.machine.arch)
    (before.bus.machine.arch.ip+3) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageGcFinishCallBeats before.bus.machine.arch))
      (fullImageGcFinishCallBeats before.bus.machine.arch)
      (fullImageGcFinishCallRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageGcFinishCallWritten before)
      (fullImageGcFinishCallArch before.bus.machine.arch) rfl history
      (fullImageGc_finish_call_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageGcFinishCallRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImageGc_finish_call_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageGcFinishCallReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImageGcFinishCallReturned profiles before).bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip+3+0xffac ∧
    (fullImageGcFinishCallReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+3+0xffac ∧
    (fullImageGcFinishCallReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-2 ∧
    (fullImageGcFinishCallReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageGcFinishCallReturned profiles before).bus.machine.arch.memory = fullImageGcFinishCallWorld before.bus.machine.arch ∧
    (fullImageGcFinishCallReturned profiles before).world = fullImageGcFinishCallWorld before.bus.machine.arch ∧
    (fullImageGcFinishCallReturned profiles before).inputs = before.inputs ∧
    (fullImageGcFinishCallReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullCompile_gc_finish_call_returned_core {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 321) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcFinishCallReturned profiles before).bus.machine.arch := by
  exact runtimeOriginalWindow_gcFinish_step_321
    (fullCompile_gcFinish_originalWindow compiled runtime) cs entry

/-- The actual post-CALL stack contains raw324 and both execution cursors
point to raw240; none of these values is an input contract. -/
theorem fullImageGc_finish_call_returned_entry (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (entry : before.bus.machine.arch.ip = 321) :
    (fullImageGcFinishCallReturned profiles before).bus.machine.arch.ip = 240 ∧
    (fullImageGcFinishCallReturned profiles before).bus.machine.prefetch.nextOffset = 240 ∧
    SectorLisp.X86.loadWord (fullImageGcFinishCallReturned profiles before).bus.machine.arch .ss
      ((fullImageGcFinishCallReturned profiles before).bus.machine.arch.regs .sp) = 324 := by
  refine ⟨?_,?_,?_⟩
  · change before.bus.machine.arch.ip+3+0xffac = 240
    rw [entry]; rfl
  · change before.bus.machine.arch.ip+3+0xffac = 240
    rw [entry]; rfl
  · change SectorLisp.X86.read16 (fullImageGcFinishCallWorld before.bus.machine.arch)
      (fullImageGcFinishCallAddress before.bus.machine.arch) = 324
    rw [fullImageGcFinishCallWorld,SectorLisp.X86.write16_at,entry]
    rfl

theorem fullImageGcFinishCallReturned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageGcFinishCallReturned profiles before).bus.machine.arch.flags
      (fullImageGcFinishCallReturned profiles before).bus.machine.pending
      (fullImageGcFinishCallReturned profiles before).bus.machine.recognition
      (fullImageGcFinishCallReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageGcFinishCallReturned,InputControl.afterInstruction,fullImageGcFinishCallRetired,
      ExecutionPhases.retire,fullImageGcFinishCallWritten,ExecutionPhases.refreshed,fullImageGcFinishCallData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcFinishCallConsumed,fullImageFreshTwoConsumed,
      fullImageGcFinishCallDecoded,fullImageGcFinishCallArch,Retirement.finishData,
      Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      Prefetch.reinitialize,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,OperandBus.refresh,OperandBus.ramPlatform,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageGcFinishCallReturned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcFinishCallReturned profiles before).bus
      (fullImageGcFinishCallReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageGcFinishCallReturned,InputControl.afterInstruction,
    fullImageGcFinishCallRetired,ExecutionPhases.retire,fullImageGcFinishCallDecoded,Retirement.finishData,
    Retirement.needsQueueReset,Prefetch.reinitialize,fullImageGcFinishCallWritten,ExecutionPhases.refreshed,
    fullImageGcFinishCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcFinishCallConsumed,fullImageFreshTwoConsumed,
    OperandBus.refresh,OperandBus.ramPlatform,unlocked] using noGrant

theorem fullImageGc_finish_call_returned_control (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageGcFinishCallReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageGcFinishCallReturned profiles before).bus.machine.mode = .running ∧
    (fullImageGcFinishCallReturned profiles before).previousReset = before.previousReset ∧
    (fullImageGcFinishCallReturned profiles before).phase = before.phase ∧
    (fullImageGcFinishCallReturned profiles before).bus.cycleActive = (fullImageGcFinishCallData before).bus.cycleActive ∧
    (fullImageGcFinishCallReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageGcFinishCallReturned profiles before).bus.machine.locked = false ∧
    (fullImageGcFinishCallReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The same returned state retains every compiler-owned byte view when
its actual stack write lies in the reserved interval. -/
theorem fullCompile_gc_finish_call_returned_byte_views {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2))
    (floor : 4096 ≤ (before.bus.machine.arch.regs .sp-2).toNat) :
    RuntimePatchesLoaded image (fullImageGcFinishCallReturned profiles before).bus.machine.arch ∧
    CodeBytesLoaded image (fullImageGcFinishCallReturned profiles before).bus.machine.arch ∧
    DataBytesLoaded image (fullImageGcFinishCallReturned profiles before).bus.machine.arch := by
  have memory : (fullImageGcFinishCallReturned profiles before).bus.machine.arch.memory =
      (SectorLisp.X86.storeWord before.bus.machine.arch .ss
        (before.bus.machine.arch.regs .sp-2) (before.bus.machine.arch.ip+3)).memory := rfl
  refine ⟨?_,?_,?_⟩
  · intro offset byte member
    rw [memory]
    exact (runtime.fullImage_stack_store compiled layout.ss layout.upper
      (value := (before.bus.machine.arch.ip+3))) offset byte member
  · intro offset byte member
    rw [memory]
    exact (code.fullImage_stack_store compiled layout.ss layout.upper
      (value := (before.bus.machine.arch.ip+3))) offset byte member
  · intro offset byte member
    rw [memory]
    exact (data.fullImage_stack_store compiled layout floor
      (value := (before.bus.machine.arch.ip+3))) offset byte member


end SlispCompiler.Correctness
