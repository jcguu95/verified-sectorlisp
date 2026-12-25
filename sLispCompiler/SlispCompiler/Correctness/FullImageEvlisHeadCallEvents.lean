import SlispCompiler.Correctness.FullImageEvlisHeadCallParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageEvlisHeadCallAddress (before : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (before.segments .ss) (before.regs .sp-2)

def fullImageEvlisHeadCallWorld (before : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 before.memory (fullImageEvlisHeadCallAddress before) (before.ip+3)

def fullImageEvlisHeadCallBeats (before : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageEvlisHeadCallAddress before) (before.ip+3)

def fullImageEvlisHeadCallArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.callRelative 0x00af) 3 before

/-- The saved word is the decoded next IP, derived from length three. -/
theorem fullImage_evlis_head_call_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 3 fullImageEvlisHeadCallDecoded.instruction
      before before.memory (fullImageEvlisHeadCallBeats before) (fullImageEvlisHeadCallArch before)
      (fullImageEvlisHeadCallWorld before) := by
  exact fullImageRam_nearCall_action profiles 0x00af before

def fullImageEvlisHeadCallData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageEvlisHeadCallConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageEvlisHeadCallWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageEvlisHeadCallData before).bus
    (fullImageEvlisHeadCallWorld before.bus.machine.arch),fullImageEvlisHeadCallWorld before.bus.machine.arch⟩

def fullImageEvlisHeadCallRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageEvlisHeadCallDecoded.instruction before.bus.machine
    (fullImageEvlisHeadCallWritten before) (fullImageEvlisHeadCallArch before.bus.machine.arch)

def fullImageEvlisHeadCallReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageEvlisHeadCallRetired profiles before) before.inputs

/-- Real fetch, stack write epochs and CALL retirement share one witness.
No completed history or expected stack word is supplied as an assumption. -/
theorem fullCompile_evlis_head_call_event_step {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : before.bus.machine.prefetch.bytes = [0xe8]) (next : before.bus.machine.prefetch.nextOffset = 232)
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
      (.ordinary (.instruction (fullImageEvlisHeadCallEvents before.bus.machine)
        (fullImageGcReadEpochEvents (fullImageEvlisHeadCallBeats before.bus.machine.arch))
        (fullImageEvlisHeadCallBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageEvlisHeadCallReturned profiles before)) := by
  let parsed := fullCompile_evlis_head_call_parsed compiled runtime cs queued next owner
  have dataGrant : BusControl.grantDecision (fullImageEvlisHeadCallData before).bus before.inputs.hold = none := by
    simpa [fullImageEvlisHeadCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageEvlisHeadCallConsumed,fullImageFreshTwoConsumed,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImageEvlisHeadCallData before)
    (inputs := before.inputs) (fullImageEvlisHeadCallAddress before.bus.machine.arch)
    (before.bus.machine.arch.ip+3) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageEvlisHeadCallBeats before.bus.machine.arch))
      (fullImageEvlisHeadCallBeats before.bus.machine.arch)
      (fullImageEvlisHeadCallRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageEvlisHeadCallWritten before)
      (fullImageEvlisHeadCallArch before.bus.machine.arch) rfl history
      (fullImage_evlis_head_call_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageEvlisHeadCallRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_evlis_head_call_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageEvlisHeadCallReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImageEvlisHeadCallReturned profiles before).bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip+3+0x00af ∧
    (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+3+0x00af ∧
    (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-2 ∧
    (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch.memory = fullImageEvlisHeadCallWorld before.bus.machine.arch ∧
    (fullImageEvlisHeadCallReturned profiles before).world = fullImageEvlisHeadCallWorld before.bus.machine.arch ∧
    (fullImageEvlisHeadCallReturned profiles before).inputs = before.inputs ∧
    (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Actual CALL bytes exclude interrupt decoder alternatives. -/
theorem fullCompile_evlis_head_call_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=231) :
    SectorLisp.X86.RuntimeCore.Step st (fullImageEvlisHeadCallArch st) := by
  have window := fullCompile_evlisPrelude_originalWindow compiled runtime
  have byte0 : st.memory (SectorLisp.X86.physical (st.segments .cs) st.ip)=0xe8 := by rw [entry,cs];exact window 4 (by decide)
  have byte1 : st.memory (SectorLisp.X86.physical (st.segments .cs) (st.ip+1))=0xaf := by rw [entry,cs];exact window 5 (by decide)
  have byte2 : st.memory (SectorLisp.X86.physical (st.segments .cs) (st.ip+2))=0x00 := by rw [entry,cs];exact window 6 (by decide)
  have fetched : SectorLisp.X86.fetch st=232::175::0::(SectorLisp.X86.fetch st).drop 3 := by
    change (st.memory (SectorLisp.X86.physical (st.segments .cs) (st.ip+0))).toNat::_::_::_=_
    simp only [show st.ip+0=st.ip by simp,byte0]
    change 232::(st.memory (SectorLisp.X86.physical (st.segments .cs) (st.ip+1))).toNat::(st.memory (SectorLisp.X86.physical (st.segments .cs) (st.ip+2))).toNat::_=_
    rw [byte1,byte2];rfl
  have decoded : SectorLisp.X86.RuntimeCore.decode (SectorLisp.X86.fetch st)=some (.base (.base (.core (.callRelative 0x00af))),3) := by rw [fetched];rfl
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,decoded];rfl⟩

theorem fullCompile_evlis_head_call_returned_core {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 231) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch := by
  have cpu := fullCompile_evlis_head_call_cpu compiled runtime cs entry
  exact SectorLisp.X86.ArchitectureCore.base_step_lift cpu


/-- The actual post-CALL stack contains raw234 and both execution cursors
point to raw409; none of these values is an input contract. -/
theorem fullImage_evlis_head_call_returned_entry (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (entry : before.bus.machine.arch.ip = 231) :
    (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch.ip = 409 ∧
    (fullImageEvlisHeadCallReturned profiles before).bus.machine.prefetch.nextOffset = 409 ∧
    SectorLisp.X86.loadWord (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch .ss
      ((fullImageEvlisHeadCallReturned profiles before).bus.machine.arch.regs .sp) = 234 := by
  refine ⟨?_,?_,?_⟩
  · change before.bus.machine.arch.ip+3+0x00af = 409
    rw [entry]; rfl
  · change before.bus.machine.arch.ip+3+0x00af = 409
    rw [entry]; rfl
  · change SectorLisp.X86.read16 (fullImageEvlisHeadCallWorld before.bus.machine.arch)
      (fullImageEvlisHeadCallAddress before.bus.machine.arch) = 234
    rw [fullImageEvlisHeadCallWorld,SectorLisp.X86.write16_at,entry]
    rfl

theorem fullImageEvlisHeadCallReturned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch.flags
      (fullImageEvlisHeadCallReturned profiles before).bus.machine.pending
      (fullImageEvlisHeadCallReturned profiles before).bus.machine.recognition
      (fullImageEvlisHeadCallReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageEvlisHeadCallReturned,InputControl.afterInstruction,fullImageEvlisHeadCallRetired,
      ExecutionPhases.retire,fullImageEvlisHeadCallWritten,ExecutionPhases.refreshed,fullImageEvlisHeadCallData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageEvlisHeadCallConsumed,fullImageFreshTwoConsumed,
      fullImageEvlisHeadCallDecoded,fullImageEvlisHeadCallArch,Retirement.finishData,
      Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      Prefetch.reinitialize,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,OperandBus.refresh,OperandBus.ramPlatform,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageEvlisHeadCallReturned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageEvlisHeadCallReturned profiles before).bus
      (fullImageEvlisHeadCallReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageEvlisHeadCallReturned,InputControl.afterInstruction,
    fullImageEvlisHeadCallRetired,ExecutionPhases.retire,fullImageEvlisHeadCallDecoded,Retirement.finishData,
    Retirement.needsQueueReset,Prefetch.reinitialize,fullImageEvlisHeadCallWritten,ExecutionPhases.refreshed,
    fullImageEvlisHeadCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageEvlisHeadCallConsumed,fullImageFreshTwoConsumed,
    OperandBus.refresh,OperandBus.ramPlatform,unlocked] using noGrant

theorem fullImage_evlis_head_call_returned_control (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageEvlisHeadCallReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageEvlisHeadCallReturned profiles before).bus.machine.mode = .running ∧
    (fullImageEvlisHeadCallReturned profiles before).previousReset = before.previousReset ∧
    (fullImageEvlisHeadCallReturned profiles before).phase = before.phase ∧
    (fullImageEvlisHeadCallReturned profiles before).bus.cycleActive = (fullImageEvlisHeadCallData before).bus.cycleActive ∧
    (fullImageEvlisHeadCallReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageEvlisHeadCallReturned profiles before).bus.machine.locked = false ∧
    (fullImageEvlisHeadCallReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The same returned state retains every compiler-owned byte view when
its actual stack write lies in the reserved interval. -/
theorem fullCompile_evlis_head_call_returned_byte_views {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2))
    (floor : 4096 ≤ (before.bus.machine.arch.regs .sp-2).toNat) :
    RuntimePatchesLoaded image (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch ∧
    CodeBytesLoaded image (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch ∧
    DataBytesLoaded image (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch := by
  have memory : (fullImageEvlisHeadCallReturned profiles before).bus.machine.arch.memory =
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
