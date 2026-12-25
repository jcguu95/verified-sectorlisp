import SlispCompiler.Correctness.FullImagePairlisSecondConsCallParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePairlisSecondConsCallAddress (before : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (before.segments .ss) (before.regs .sp-2)

def fullImagePairlisSecondConsCallWorld (before : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 before.memory (fullImagePairlisSecondConsCallAddress before) (before.ip+3)

def fullImagePairlisSecondConsCallBeats (before : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImagePairlisSecondConsCallAddress before) (before.ip+3)

def fullImagePairlisSecondConsCallArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.callRelative 0xff85) 3 before

/-- The saved word is the decoded next IP, derived from length three. -/
theorem fullImage_pairlis_second_cons_call_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 3 fullImagePairlisSecondConsCallDecoded.instruction
      before before.memory (fullImagePairlisSecondConsCallBeats before) (fullImagePairlisSecondConsCallArch before)
      (fullImagePairlisSecondConsCallWorld before) := by
  exact fullImageRam_nearCall_action profiles 0xff85 before

def fullImagePairlisSecondConsCallData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImagePairlisSecondConsCallConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImagePairlisSecondConsCallWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImagePairlisSecondConsCallData before).bus
    (fullImagePairlisSecondConsCallWorld before.bus.machine.arch),fullImagePairlisSecondConsCallWorld before.bus.machine.arch⟩

def fullImagePairlisSecondConsCallRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImagePairlisSecondConsCallDecoded.instruction before.bus.machine
    (fullImagePairlisSecondConsCallWritten before) (fullImagePairlisSecondConsCallArch before.bus.machine.arch)

def fullImagePairlisSecondConsCallReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImagePairlisSecondConsCallRetired profiles before) before.inputs

/-- Real fetch, stack write epochs and CALL retirement share one witness.
No completed history or expected stack word is supplied as an assumption. -/
theorem fullCompile_pairlis_second_cons_call_event_step {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 360)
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
      (.ordinary (.instruction (fullImagePairlisSecondConsCallEvents before.bus.machine)
        (fullImageGcReadEpochEvents (fullImagePairlisSecondConsCallBeats before.bus.machine.arch))
        (fullImagePairlisSecondConsCallBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImagePairlisSecondConsCallReturned profiles before)) := by
  let parsed := fullCompile_pairlis_second_cons_call_parsed compiled runtime cs fresh next owner
  have dataGrant : BusControl.grantDecision (fullImagePairlisSecondConsCallData before).bus before.inputs.hold = none := by
    simpa [fullImagePairlisSecondConsCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImagePairlisSecondConsCallConsumed,fullImageFreshTripleConsumed,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImagePairlisSecondConsCallData before)
    (inputs := before.inputs) (fullImagePairlisSecondConsCallAddress before.bus.machine.arch)
    (before.bus.machine.arch.ip+3) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImagePairlisSecondConsCallBeats before.bus.machine.arch))
      (fullImagePairlisSecondConsCallBeats before.bus.machine.arch)
      (fullImagePairlisSecondConsCallRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImagePairlisSecondConsCallWritten before)
      (fullImagePairlisSecondConsCallArch before.bus.machine.arch) rfl history
      (fullImage_pairlis_second_cons_call_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImagePairlisSecondConsCallRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_pairlis_second_cons_call_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip+3+0xff85 ∧
    (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+3+0xff85 ∧
    (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-2 ∧
    (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch.memory = fullImagePairlisSecondConsCallWorld before.bus.machine.arch ∧
    (fullImagePairlisSecondConsCallReturned profiles before).world = fullImagePairlisSecondConsCallWorld before.bus.machine.arch ∧
    (fullImagePairlisSecondConsCallReturned profiles before).inputs = before.inputs ∧
    (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullCompile_pairlis_second_cons_call_returned_core {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 360) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch := by
  exact fullCompile_pairlis_site_core .secondCons false compiled runtime cs entry


/-- The actual post-CALL stack contains raw363 and both execution cursors
point to raw240; none of these values is an input contract. -/
theorem fullImage_pairlis_second_cons_call_returned_entry (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (entry : before.bus.machine.arch.ip = 360) :
    (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch.ip = 240 ∧
    (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.prefetch.nextOffset = 240 ∧
    SectorLisp.X86.loadWord (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch .ss
      ((fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch.regs .sp) = 363 := by
  refine ⟨?_,?_,?_⟩
  · change before.bus.machine.arch.ip+3+0xff85 = 240
    rw [entry]; rfl
  · change before.bus.machine.arch.ip+3+0xff85 = 240
    rw [entry]; rfl
  · change SectorLisp.X86.read16 (fullImagePairlisSecondConsCallWorld before.bus.machine.arch)
      (fullImagePairlisSecondConsCallAddress before.bus.machine.arch) = 363
    rw [fullImagePairlisSecondConsCallWorld,SectorLisp.X86.write16_at,entry]
    rfl

theorem fullImagePairlisSecondConsCallReturned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch.flags
      (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.pending
      (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.recognition
      (fullImagePairlisSecondConsCallReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImagePairlisSecondConsCallReturned,InputControl.afterInstruction,fullImagePairlisSecondConsCallRetired,
      ExecutionPhases.retire,fullImagePairlisSecondConsCallWritten,ExecutionPhases.refreshed,fullImagePairlisSecondConsCallData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisSecondConsCallConsumed,fullImageFreshTripleConsumed,
      fullImagePairlisSecondConsCallDecoded,fullImagePairlisSecondConsCallArch,Retirement.finishData,
      Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      Prefetch.reinitialize,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,OperandBus.refresh,OperandBus.ramPlatform,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImagePairlisSecondConsCallReturned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImagePairlisSecondConsCallReturned profiles before).bus
      (fullImagePairlisSecondConsCallReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImagePairlisSecondConsCallReturned,InputControl.afterInstruction,
    fullImagePairlisSecondConsCallRetired,ExecutionPhases.retire,fullImagePairlisSecondConsCallDecoded,Retirement.finishData,
    Retirement.needsQueueReset,Prefetch.reinitialize,fullImagePairlisSecondConsCallWritten,ExecutionPhases.refreshed,
    fullImagePairlisSecondConsCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImagePairlisSecondConsCallConsumed,fullImageFreshTripleConsumed,
    OperandBus.refresh,OperandBus.ramPlatform,unlocked] using noGrant

theorem fullImage_pairlis_second_cons_call_returned_control (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.mode = .running ∧
    (fullImagePairlisSecondConsCallReturned profiles before).previousReset = before.previousReset ∧
    (fullImagePairlisSecondConsCallReturned profiles before).phase = before.phase ∧
    (fullImagePairlisSecondConsCallReturned profiles before).bus.cycleActive = (fullImagePairlisSecondConsCallData before).bus.cycleActive ∧
    (fullImagePairlisSecondConsCallReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.locked = false ∧
    (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The same returned state retains every compiler-owned byte view when
its actual stack write lies in the reserved interval. -/
theorem fullCompile_pairlis_second_cons_call_returned_byte_views {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2))
    (floor : 4096 ≤ (before.bus.machine.arch.regs .sp-2).toNat) :
    RuntimePatchesLoaded image (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch ∧
    CodeBytesLoaded image (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch ∧
    DataBytesLoaded image (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch := by
  have memory : (fullImagePairlisSecondConsCallReturned profiles before).bus.machine.arch.memory =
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
