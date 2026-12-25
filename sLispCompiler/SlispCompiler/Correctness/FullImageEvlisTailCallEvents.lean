import SlispCompiler.Correctness.FullImageEvlisTailCallParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageEvlisTailCallAddress (before : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (before.segments .ss) (before.regs .sp-2)

def fullImageEvlisTailCallWorld (before : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 before.memory (fullImageEvlisTailCallAddress before) (before.ip+3)

def fullImageEvlisTailCallBeats (before : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageEvlisTailCallAddress before) (before.ip+3)

def fullImageEvlisTailCallArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.callRelative 0xfff0) 3 before

/-- The saved word is the decoded next IP, derived from length three. -/
theorem fullImage_evlis_tail_call_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 3 fullImageEvlisTailCallDecoded.instruction
      before before.memory (fullImageEvlisTailCallBeats before) (fullImageEvlisTailCallArch before)
      (fullImageEvlisTailCallWorld before) := by
  exact fullImageRam_nearCall_action profiles 0xfff0 before

def fullImageEvlisTailCallData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageEvlisTailCallConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageEvlisTailCallWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageEvlisTailCallData before).bus
    (fullImageEvlisTailCallWorld before.bus.machine.arch),fullImageEvlisTailCallWorld before.bus.machine.arch⟩

def fullImageEvlisTailCallRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageEvlisTailCallDecoded.instruction before.bus.machine
    (fullImageEvlisTailCallWritten before) (fullImageEvlisTailCallArch before.bus.machine.arch)

def fullImageEvlisTailCallReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageEvlisTailCallRetired profiles before) before.inputs

/-- Real fetch, stack write epochs and CALL retirement share one witness.
No completed history or expected stack word is supplied as an assumption. -/
theorem fullCompile_evlis_tail_call_event_step {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 236)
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
      (.ordinary (.instruction (fullImageEvlisTailCallEvents before.bus.machine)
        (fullImageGcReadEpochEvents (fullImageEvlisTailCallBeats before.bus.machine.arch))
        (fullImageEvlisTailCallBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageEvlisTailCallReturned profiles before)) := by
  let parsed := fullCompile_evlis_tail_call_parsed compiled runtime cs fresh next owner
  have dataGrant : BusControl.grantDecision (fullImageEvlisTailCallData before).bus before.inputs.hold = none := by
    simpa [fullImageEvlisTailCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageEvlisTailCallConsumed,fullImageFreshTripleConsumed,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImageEvlisTailCallData before)
    (inputs := before.inputs) (fullImageEvlisTailCallAddress before.bus.machine.arch)
    (before.bus.machine.arch.ip+3) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageEvlisTailCallBeats before.bus.machine.arch))
      (fullImageEvlisTailCallBeats before.bus.machine.arch)
      (fullImageEvlisTailCallRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageEvlisTailCallWritten before)
      (fullImageEvlisTailCallArch before.bus.machine.arch) rfl history
      (fullImage_evlis_tail_call_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageEvlisTailCallRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_evlis_tail_call_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageEvlisTailCallReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImageEvlisTailCallReturned profiles before).bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip+3+0xfff0 ∧
    (fullImageEvlisTailCallReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+3+0xfff0 ∧
    (fullImageEvlisTailCallReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-2 ∧
    (fullImageEvlisTailCallReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageEvlisTailCallReturned profiles before).bus.machine.arch.memory = fullImageEvlisTailCallWorld before.bus.machine.arch ∧
    (fullImageEvlisTailCallReturned profiles before).world = fullImageEvlisTailCallWorld before.bus.machine.arch ∧
    (fullImageEvlisTailCallReturned profiles before).inputs = before.inputs ∧
    (fullImageEvlisTailCallReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Actual CALL bytes exclude interrupt decoder alternatives. -/
theorem fullCompile_evlis_tail_call_cpu {text : String} {image : Image} {st : SectorLisp.X86.State}
    (compiled : Full.compile text=.ok image) (runtime : RuntimePatchesLoaded image st)
    (cs : st.segments .cs=BitVec.ofNat 16 image.executionSegment) (entry : st.ip=236) :
    SectorLisp.X86.RuntimeCore.Step st (fullImageEvlisTailCallArch st) := by
  have window := fullCompile_evlisTail_originalWindow compiled runtime
  have byte0 : st.memory (SectorLisp.X86.physical (st.segments .cs) st.ip)=0xe8 := by rw [entry,cs];exact window 2 (by decide)
  have byte1 : st.memory (SectorLisp.X86.physical (st.segments .cs) (st.ip+1))=0xf0 := by rw [entry,cs];exact window 3 (by decide)
  have byte2 : st.memory (SectorLisp.X86.physical (st.segments .cs) (st.ip+2))=0xff := by rw [entry,cs];exact window 4 (by decide)
  have fetched : SectorLisp.X86.fetch st=232::240::255::(SectorLisp.X86.fetch st).drop 3 := by
    change (st.memory (SectorLisp.X86.physical (st.segments .cs) (st.ip+0))).toNat::_::_::_=_
    simp only [show st.ip+0=st.ip by simp,byte0]
    change 232::(st.memory (SectorLisp.X86.physical (st.segments .cs) (st.ip+1))).toNat::(st.memory (SectorLisp.X86.physical (st.segments .cs) (st.ip+2))).toNat::_=_
    rw [byte1,byte2];rfl
  have decoded : SectorLisp.X86.RuntimeCore.decode (SectorLisp.X86.fetch st)=some (.base (.base (.core (.callRelative 0xfff0))),3) := by rw [fetched];rfl
  exact ⟨false,by simp [SectorLisp.X86.RuntimeCore.stepWithAuxiliary,decoded];rfl⟩

theorem fullCompile_evlis_tail_call_returned_core {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 236) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageEvlisTailCallReturned profiles before).bus.machine.arch := by
  have cpu := fullCompile_evlis_tail_call_cpu compiled runtime cs entry
  exact SectorLisp.X86.ArchitectureCore.base_step_lift cpu


/-- The actual post-CALL stack contains raw435 and both execution cursors
point to raw223; none of these values is an input contract. -/
theorem fullImage_evlis_tail_call_returned_entry (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (entry : before.bus.machine.arch.ip = 236) :
    (fullImageEvlisTailCallReturned profiles before).bus.machine.arch.ip = 223 ∧
    (fullImageEvlisTailCallReturned profiles before).bus.machine.prefetch.nextOffset = 223 ∧
    SectorLisp.X86.loadWord (fullImageEvlisTailCallReturned profiles before).bus.machine.arch .ss
      ((fullImageEvlisTailCallReturned profiles before).bus.machine.arch.regs .sp) = 239 := by
  refine ⟨?_,?_,?_⟩
  · change before.bus.machine.arch.ip+3+0xfff0 = 223
    rw [entry]; rfl
  · change before.bus.machine.arch.ip+3+0xfff0 = 223
    rw [entry]; rfl
  · change SectorLisp.X86.read16 (fullImageEvlisTailCallWorld before.bus.machine.arch)
      (fullImageEvlisTailCallAddress before.bus.machine.arch) = 239
    rw [fullImageEvlisTailCallWorld,SectorLisp.X86.write16_at,entry]
    rfl

theorem fullImageEvlisTailCallReturned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageEvlisTailCallReturned profiles before).bus.machine.arch.flags
      (fullImageEvlisTailCallReturned profiles before).bus.machine.pending
      (fullImageEvlisTailCallReturned profiles before).bus.machine.recognition
      (fullImageEvlisTailCallReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageEvlisTailCallReturned,InputControl.afterInstruction,fullImageEvlisTailCallRetired,
      ExecutionPhases.retire,fullImageEvlisTailCallWritten,ExecutionPhases.refreshed,fullImageEvlisTailCallData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageEvlisTailCallConsumed,fullImageFreshTripleConsumed,
      fullImageEvlisTailCallDecoded,fullImageEvlisTailCallArch,Retirement.finishData,
      Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      Prefetch.reinitialize,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,OperandBus.refresh,OperandBus.ramPlatform,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageEvlisTailCallReturned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageEvlisTailCallReturned profiles before).bus
      (fullImageEvlisTailCallReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageEvlisTailCallReturned,InputControl.afterInstruction,
    fullImageEvlisTailCallRetired,ExecutionPhases.retire,fullImageEvlisTailCallDecoded,Retirement.finishData,
    Retirement.needsQueueReset,Prefetch.reinitialize,fullImageEvlisTailCallWritten,ExecutionPhases.refreshed,
    fullImageEvlisTailCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageEvlisTailCallConsumed,fullImageFreshTripleConsumed,
    OperandBus.refresh,OperandBus.ramPlatform,unlocked] using noGrant

theorem fullImage_evlis_tail_call_returned_control (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageEvlisTailCallReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageEvlisTailCallReturned profiles before).bus.machine.mode = .running ∧
    (fullImageEvlisTailCallReturned profiles before).previousReset = before.previousReset ∧
    (fullImageEvlisTailCallReturned profiles before).phase = before.phase ∧
    (fullImageEvlisTailCallReturned profiles before).bus.cycleActive = (fullImageEvlisTailCallData before).bus.cycleActive ∧
    (fullImageEvlisTailCallReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageEvlisTailCallReturned profiles before).bus.machine.locked = false ∧
    (fullImageEvlisTailCallReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The same returned state retains every compiler-owned byte view when
its actual stack write lies in the reserved interval. -/
theorem fullCompile_evlis_tail_call_returned_byte_views {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2))
    (floor : 4096 ≤ (before.bus.machine.arch.regs .sp-2).toNat) :
    RuntimePatchesLoaded image (fullImageEvlisTailCallReturned profiles before).bus.machine.arch ∧
    CodeBytesLoaded image (fullImageEvlisTailCallReturned profiles before).bus.machine.arch ∧
    DataBytesLoaded image (fullImageEvlisTailCallReturned profiles before).bus.machine.arch := by
  have memory : (fullImageEvlisTailCallReturned profiles before).bus.machine.arch.memory =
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
