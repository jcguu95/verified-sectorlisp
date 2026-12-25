import SlispCompiler.Correctness.FullImageGcCdrCallParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcCdrCallAddress (before : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (before.segments .ss) (before.regs .sp-2)

def fullImageGcCdrCallWorld (before : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 before.memory (fullImageGcCdrCallAddress before) (before.ip+3)

def fullImageGcCdrCallBeats (before : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageGcCdrCallAddress before) (before.ip+3)

def fullImageGcCdrCallArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.callRelative 0xfff0) 3 before

/-- The saved word is the decoded next IP, derived from length three. -/
theorem fullImageGc_cdr_call_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 3 fullImageGcCdrCallDecoded.instruction
      before before.memory (fullImageGcCdrCallBeats before) (fullImageGcCdrCallArch before)
      (fullImageGcCdrCallWorld before) := by
  exact fullImageRam_nearCall_action profiles 0xfff0 before

def fullImageGcCdrCallData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageGcCdrCallConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageGcCdrCallWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageGcCdrCallData before).bus
    (fullImageGcCdrCallWorld before.bus.machine.arch),fullImageGcCdrCallWorld before.bus.machine.arch⟩

def fullImageGcCdrCallRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageGcCdrCallDecoded.instruction before.bus.machine
    (fullImageGcCdrCallWritten before) (fullImageGcCdrCallArch before.bus.machine.arch)

def fullImageGcCdrCallReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageGcCdrCallRetired profiles before) before.inputs

/-- Real fetch, stack write epochs and CALL retirement share one witness.
No completed history or expected stack word is supplied as an assumption. -/
theorem fullCompile_gc_cdr_call_event_step {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : before.bus.machine.prefetch.bytes = [0xe8]) (next : before.bus.machine.prefetch.nextOffset = 318)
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
      (.ordinary (.instruction (fullImageGcCdrCallEvents before.bus.machine)
        (fullImageGcReadEpochEvents (fullImageGcCdrCallBeats before.bus.machine.arch))
        (fullImageGcCdrCallBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageGcCdrCallReturned profiles before)) := by
  let parsed := fullCompile_gc_cdr_call_parsed compiled runtime cs queued next owner
  have dataGrant : BusControl.grantDecision (fullImageGcCdrCallData before).bus before.inputs.hold = none := by
    simpa [fullImageGcCdrCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageGcCdrCallConsumed,fullImageFreshTwoConsumed,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImageGcCdrCallData before)
    (inputs := before.inputs) (fullImageGcCdrCallAddress before.bus.machine.arch)
    (before.bus.machine.arch.ip+3) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageGcCdrCallBeats before.bus.machine.arch))
      (fullImageGcCdrCallBeats before.bus.machine.arch)
      (fullImageGcCdrCallRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageGcCdrCallWritten before)
      (fullImageGcCdrCallArch before.bus.machine.arch) rfl history
      (fullImageGc_cdr_call_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageGcCdrCallRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImageGc_cdr_call_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageGcCdrCallReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImageGcCdrCallReturned profiles before).bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip+3+0xfff0 ∧
    (fullImageGcCdrCallReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+3+0xfff0 ∧
    (fullImageGcCdrCallReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-2 ∧
    (fullImageGcCdrCallReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageGcCdrCallReturned profiles before).bus.machine.arch.memory = fullImageGcCdrCallWorld before.bus.machine.arch ∧
    (fullImageGcCdrCallReturned profiles before).world = fullImageGcCdrCallWorld before.bus.machine.arch ∧
    (fullImageGcCdrCallReturned profiles before).inputs = before.inputs ∧
    (fullImageGcCdrCallReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullCompile_gc_cdr_call_returned_core {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 317) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcCdrCallReturned profiles before).bus.machine.arch := by
  exact runtimeOriginalWindow_gcCdr_step_317
    (fullCompile_gcCdr_originalWindow compiled runtime) cs entry

/-- The actual post-CALL stack contains raw320 and both execution cursors
point to raw304; none of these values is an input contract. -/
theorem fullImageGc_cdr_call_returned_entry (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (entry : before.bus.machine.arch.ip = 317) :
    (fullImageGcCdrCallReturned profiles before).bus.machine.arch.ip = 304 ∧
    (fullImageGcCdrCallReturned profiles before).bus.machine.prefetch.nextOffset = 304 ∧
    SectorLisp.X86.loadWord (fullImageGcCdrCallReturned profiles before).bus.machine.arch .ss
      ((fullImageGcCdrCallReturned profiles before).bus.machine.arch.regs .sp) = 320 := by
  refine ⟨?_,?_,?_⟩
  · change before.bus.machine.arch.ip+3+0xfff0 = 304
    rw [entry]; rfl
  · change before.bus.machine.arch.ip+3+0xfff0 = 304
    rw [entry]; rfl
  · change SectorLisp.X86.read16 (fullImageGcCdrCallWorld before.bus.machine.arch)
      (fullImageGcCdrCallAddress before.bus.machine.arch) = 320
    rw [fullImageGcCdrCallWorld,SectorLisp.X86.write16_at,entry]
    rfl

theorem fullImageGcCdrCallReturned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageGcCdrCallReturned profiles before).bus.machine.arch.flags
      (fullImageGcCdrCallReturned profiles before).bus.machine.pending
      (fullImageGcCdrCallReturned profiles before).bus.machine.recognition
      (fullImageGcCdrCallReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageGcCdrCallReturned,InputControl.afterInstruction,fullImageGcCdrCallRetired,
      ExecutionPhases.retire,fullImageGcCdrCallWritten,ExecutionPhases.refreshed,fullImageGcCdrCallData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcCdrCallConsumed,fullImageFreshTwoConsumed,
      fullImageGcCdrCallDecoded,fullImageGcCdrCallArch,Retirement.finishData,
      Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      Prefetch.reinitialize,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,OperandBus.refresh,OperandBus.ramPlatform,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageGcCdrCallReturned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcCdrCallReturned profiles before).bus
      (fullImageGcCdrCallReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageGcCdrCallReturned,InputControl.afterInstruction,
    fullImageGcCdrCallRetired,ExecutionPhases.retire,fullImageGcCdrCallDecoded,Retirement.finishData,
    Retirement.needsQueueReset,Prefetch.reinitialize,fullImageGcCdrCallWritten,ExecutionPhases.refreshed,
    fullImageGcCdrCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcCdrCallConsumed,fullImageFreshTwoConsumed,
    OperandBus.refresh,OperandBus.ramPlatform,unlocked] using noGrant

theorem fullImageGc_cdr_call_returned_control (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageGcCdrCallReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageGcCdrCallReturned profiles before).bus.machine.mode = .running ∧
    (fullImageGcCdrCallReturned profiles before).previousReset = before.previousReset ∧
    (fullImageGcCdrCallReturned profiles before).phase = before.phase ∧
    (fullImageGcCdrCallReturned profiles before).bus.cycleActive = (fullImageGcCdrCallData before).bus.cycleActive ∧
    (fullImageGcCdrCallReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageGcCdrCallReturned profiles before).bus.machine.locked = false ∧
    (fullImageGcCdrCallReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The same returned state retains every compiler-owned byte view when
its actual stack write lies in the reserved interval. -/
theorem fullCompile_gc_cdr_call_returned_byte_views {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2))
    (floor : 4096 ≤ (before.bus.machine.arch.regs .sp-2).toNat) :
    RuntimePatchesLoaded image (fullImageGcCdrCallReturned profiles before).bus.machine.arch ∧
    CodeBytesLoaded image (fullImageGcCdrCallReturned profiles before).bus.machine.arch ∧
    DataBytesLoaded image (fullImageGcCdrCallReturned profiles before).bus.machine.arch := by
  have memory : (fullImageGcCdrCallReturned profiles before).bus.machine.arch.memory =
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

/-- Logical heap and byte views are framed across the actual CALL write,
producing the existing recursive raw304 ABI with return address320. -/
theorem fullCompile_gc_cdr_call_recursive_entry {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 317)
    {h : Heap} {mark base next : Nat} {root : Ptr}
    (heap : SectorLisp.X86.StagedHeap before.bus.machine.arch h mark base next)
    (rootWord : before.bus.machine.arch.regs .di = SectorLisp.X86.encodePtr root)
    (rootBound : SectorLisp.X86.PtrInHeap base root)
    (markWord : before.bus.machine.arch.regs .dx = SectorLisp.X86.encodeCell mark)
    (layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2))
    (floor : 4096 ≤ (before.bus.machine.arch.regs .sp-2).toNat) :
    FullImageGcRecursiveEntry image (fullImageGcCdrCallReturned profiles before).bus.machine.arch
      h mark base next root 320 := by
  have stageStore := fullImageDataStack_stagedHeap_store heap layout (before.bus.machine.arch.ip+3)
  have stage : SectorLisp.X86.StagedHeap
      (fullImageGcCdrCallReturned profiles before).bus.machine.arch h mark base next := by
    apply SectorLisp.X86.stagedHeap_frame stageStore <;> rfl
  obtain ⟨runtimeOut,codeOut,dataOut⟩ := fullCompile_gc_cdr_call_returned_byte_views
    profiles before compiled runtime code data layout floor
  have entered := fullImageGc_cdr_call_returned_entry profiles before entry
  refine ⟨stage,runtimeOut,codeOut,dataOut,entered.1,?_,rootBound,?_,?_,?_,?_,?_,?_,entered.2.2⟩
  · exact rootWord
  · exact markWord
  · exact cs
  · exact heap.ds
  · exact layout.ss
  · change 512 ≤ (before.bus.machine.arch.regs .sp-2).toNat
    omega
  · exact layout.upper

/-- One actual event witness reaches the recursive entry with its heap, byte
views, return slot, empty queue and quiet next-boundary resources. -/
theorem fullCompile_gc_cdr_call_event_recursive_entry {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : before.bus.machine.prefetch.bytes = [0xe8]) (next : before.bus.machine.prefetch.nextOffset = 318)
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none)
    (entry : before.bus.machine.arch.ip = 317)
    (unlocked : before.bus.machine.locked = false)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false)
    {h : Heap} {mark base nextHeap : Nat} {root : Ptr}
    (heap : SectorLisp.X86.StagedHeap before.bus.machine.arch h mark base nextHeap)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (rootWord : before.bus.machine.arch.regs .di = SectorLisp.X86.encodePtr root)
    (rootBound : SectorLisp.X86.PtrInHeap base root)
    (markWord : before.bus.machine.arch.regs .dx = SectorLisp.X86.encodeCell mark)
    (layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2))
    (floor : 4096 ≤ (before.bus.machine.arch.regs .sp-2).toNat) :
    ∃ out event,
      RunControl.Step environment profiles haltProfile waitProfile (.ordinary before) event (.ordinary out) ∧
      SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch out.bus.machine.arch ∧
      FullImageGcRecursiveEntry image out.bus.machine.arch h mark base nextHeap root 320 ∧
      out.bus.machine.prefetch.bytes = [] ∧ out.bus.machine.prefetch.nextOffset = 304 ∧
      out.world = out.bus.machine.arch.memory ∧ out.inputs = before.inputs ∧
      out.bus.machine.busOwner = .cpu ∧ out.bus.machine.mode = .running ∧
      out.previousReset = false ∧ out.phase = .boundary ∧ out.bus.cycleActive = false ∧
      out.bus.acknowledge = none ∧ out.bus.machine.locked = false ∧
      out.bus.machine.pending.nmi = false ∧ out.bus.machine.arch.flags.trap = false ∧
      BusControl.grantDecision out.bus out.inputs.hold = none ∧
      InterruptControl.chooseBoundary out.bus.machine.arch.flags out.bus.machine.pending
        out.bus.machine.recognition out.inputs.intr = .executeNext := by
  refine ⟨fullImageGcCdrCallReturned profiles before,
    .ordinary (.instruction (fullImageGcCdrCallEvents before.bus.machine)
      (fullImageGcReadEpochEvents (fullImageGcCdrCallBeats before.bus.machine.arch))
      (fullImageGcCdrCallBeats before.bus.machine.arch) before.inputs),
    fullCompile_gc_cdr_call_event_step profiles haltProfile waitProfile compiled runtime cs queued next owner
      platform coherent running noReset previousReset boundary idle noAcknowledge decision noGrant,
    fullCompile_gc_cdr_call_returned_core profiles before compiled runtime cs entry,
    fullCompile_gc_cdr_call_recursive_entry profiles before compiled runtime code data cs entry heap
      rootWord rootBound markWord layout floor,
    rfl,(fullImageGc_cdr_call_returned_entry profiles before entry).2.1,rfl,rfl,?_,rfl,?_,?_,?_,?_,rfl,?_,?_,
    fullImageGcCdrCallReturned_noGrant profiles before unlocked noGrant,
    fullImageGcCdrCallReturned_decision profiles before noNmi noIntr noTrap⟩
  · exact owner
  · exact previousReset
  · exact boundary
  · exact idle
  · exact noAcknowledge
  · exact noNmi
  · exact noTrap

end SlispCompiler.Correctness
