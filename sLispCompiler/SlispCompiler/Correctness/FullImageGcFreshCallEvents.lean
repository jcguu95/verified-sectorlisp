import SlispCompiler.Correctness.FullImageGcFreshCallParse

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcFreshCallAddress (before : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (before.segments .ss) (before.regs .sp-2)

def fullImageGcFreshCallWorld (before : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 before.memory (fullImageGcFreshCallAddress before) (before.ip+3)

def fullImageGcFreshCallBeats (before : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageGcFreshCallAddress before) (before.ip+3)

def fullImageGcFreshCallArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.callRelative 0xfff5) 3 before

/-- The saved word is the decoded next IP, derived from length three. -/
theorem fullImageGc_fresh_call_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 3 fullImageGcFreshCallDecoded.instruction
      before before.memory (fullImageGcFreshCallBeats before) (fullImageGcFreshCallArch before)
      (fullImageGcFreshCallWorld before) := by
  exact fullImageRam_nearCall_action profiles 0xfff5 before

def fullImageGcFreshCallData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageGcFreshCallConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageGcFreshCallWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageGcFreshCallData before).bus
    (fullImageGcFreshCallWorld before.bus.machine.arch),fullImageGcFreshCallWorld before.bus.machine.arch⟩

def fullImageGcFreshCallRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageGcFreshCallDecoded.instruction before.bus.machine
    (fullImageGcFreshCallWritten before) (fullImageGcFreshCallArch before.bus.machine.arch)

def fullImageGcFreshCallReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageGcFreshCallRetired profiles before) before.inputs

/-- Real fetch, stack write epochs and CALL retirement share one witness.
No completed history or expected stack word is supplied as an assumption. -/
theorem fullCompile_gc_fresh_call_event_step {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 312)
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
      (.ordinary (.instruction (fullImageGcFreshCallEvents before.bus.machine)
        (fullImageGcReadEpochEvents (fullImageGcFreshCallBeats before.bus.machine.arch))
        (fullImageGcFreshCallBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageGcFreshCallReturned profiles before)) := by
  let parsed := fullCompile_gc_fresh_call_parsed compiled runtime cs fresh next owner
  have dataGrant : BusControl.grantDecision (fullImageGcFreshCallData before).bus before.inputs.hold = none := by
    simpa [fullImageGcFreshCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageGcFreshCallConsumed,fullImageFreshTripleConsumed,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImageGcFreshCallData before)
    (inputs := before.inputs) (fullImageGcFreshCallAddress before.bus.machine.arch)
    (before.bus.machine.arch.ip+3) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageGcFreshCallBeats before.bus.machine.arch))
      (fullImageGcFreshCallBeats before.bus.machine.arch)
      (fullImageGcFreshCallRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageGcFreshCallWritten before)
      (fullImageGcFreshCallArch before.bus.machine.arch) rfl history
      (fullImageGc_fresh_call_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageGcFreshCallRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImageGc_fresh_call_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageGcFreshCallReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImageGcFreshCallReturned profiles before).bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip+3+0xfff5 ∧
    (fullImageGcFreshCallReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+3+0xfff5 ∧
    (fullImageGcFreshCallReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-2 ∧
    (fullImageGcFreshCallReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageGcFreshCallReturned profiles before).bus.machine.arch.memory = fullImageGcFreshCallWorld before.bus.machine.arch ∧
    (fullImageGcFreshCallReturned profiles before).world = fullImageGcFreshCallWorld before.bus.machine.arch ∧
    (fullImageGcFreshCallReturned profiles before).inputs = before.inputs ∧
    (fullImageGcFreshCallReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullCompile_gc_fresh_call_returned_core {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 312) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcFreshCallReturned profiles before).bus.machine.arch := by
  exact runtimeOriginalWindow_gcFresh_step_312
    (fullCompile_gcFresh_originalWindow compiled runtime) cs entry

/-- The actual post-CALL stack contains raw315 and both execution cursors
point to raw304; none of these values is an input contract. -/
theorem fullImageGc_fresh_call_returned_entry (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (entry : before.bus.machine.arch.ip = 312) :
    (fullImageGcFreshCallReturned profiles before).bus.machine.arch.ip = 304 ∧
    (fullImageGcFreshCallReturned profiles before).bus.machine.prefetch.nextOffset = 304 ∧
    SectorLisp.X86.loadWord (fullImageGcFreshCallReturned profiles before).bus.machine.arch .ss
      ((fullImageGcFreshCallReturned profiles before).bus.machine.arch.regs .sp) = 315 := by
  refine ⟨?_,?_,?_⟩
  · change before.bus.machine.arch.ip+3+0xfff5 = 304
    rw [entry]; rfl
  · change before.bus.machine.arch.ip+3+0xfff5 = 304
    rw [entry]; rfl
  · change SectorLisp.X86.read16 (fullImageGcFreshCallWorld before.bus.machine.arch)
      (fullImageGcFreshCallAddress before.bus.machine.arch) = 315
    rw [fullImageGcFreshCallWorld,SectorLisp.X86.write16_at,entry]
    rfl

theorem fullImageGcFreshCallReturned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageGcFreshCallReturned profiles before).bus.machine.arch.flags
      (fullImageGcFreshCallReturned profiles before).bus.machine.pending
      (fullImageGcFreshCallReturned profiles before).bus.machine.recognition
      (fullImageGcFreshCallReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageGcFreshCallReturned,InputControl.afterInstruction,fullImageGcFreshCallRetired,
      ExecutionPhases.retire,fullImageGcFreshCallWritten,ExecutionPhases.refreshed,fullImageGcFreshCallData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcFreshCallConsumed,fullImageFreshTripleConsumed,
      fullImageGcFreshCallDecoded,fullImageGcFreshCallArch,Retirement.finishData,
      Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      Prefetch.reinitialize,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,OperandBus.refresh,OperandBus.ramPlatform,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageGcFreshCallReturned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcFreshCallReturned profiles before).bus
      (fullImageGcFreshCallReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageGcFreshCallReturned,InputControl.afterInstruction,
    fullImageGcFreshCallRetired,ExecutionPhases.retire,fullImageGcFreshCallDecoded,Retirement.finishData,
    Retirement.needsQueueReset,Prefetch.reinitialize,fullImageGcFreshCallWritten,ExecutionPhases.refreshed,
    fullImageGcFreshCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcFreshCallConsumed,fullImageFreshTripleConsumed,
    OperandBus.refresh,OperandBus.ramPlatform,unlocked] using noGrant

theorem fullImageGc_fresh_call_returned_control (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageGcFreshCallReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageGcFreshCallReturned profiles before).bus.machine.mode = .running ∧
    (fullImageGcFreshCallReturned profiles before).previousReset = before.previousReset ∧
    (fullImageGcFreshCallReturned profiles before).phase = before.phase ∧
    (fullImageGcFreshCallReturned profiles before).bus.cycleActive = (fullImageGcFreshCallData before).bus.cycleActive ∧
    (fullImageGcFreshCallReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageGcFreshCallReturned profiles before).bus.machine.locked = false ∧
    (fullImageGcFreshCallReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The same returned state retains every compiler-owned byte view when
its actual stack write lies in the reserved interval. -/
theorem fullCompile_gc_fresh_call_returned_byte_views {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2))
    (floor : 4096 ≤ (before.bus.machine.arch.regs .sp-2).toNat) :
    RuntimePatchesLoaded image (fullImageGcFreshCallReturned profiles before).bus.machine.arch ∧
    CodeBytesLoaded image (fullImageGcFreshCallReturned profiles before).bus.machine.arch ∧
    DataBytesLoaded image (fullImageGcFreshCallReturned profiles before).bus.machine.arch := by
  have memory : (fullImageGcFreshCallReturned profiles before).bus.machine.arch.memory =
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
producing the existing recursive raw304 ABI with return address315. -/
theorem fullCompile_gc_fresh_call_recursive_entry {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 312)
    {h : Heap} {mark base next : Nat} {root : Ptr}
    (heap : SectorLisp.X86.StagedHeap before.bus.machine.arch h mark base next)
    (rootWord : before.bus.machine.arch.regs .di = SectorLisp.X86.encodePtr root)
    (rootBound : SectorLisp.X86.PtrInHeap base root)
    (markWord : before.bus.machine.arch.regs .dx = SectorLisp.X86.encodeCell mark)
    (layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2))
    (floor : 4096 ≤ (before.bus.machine.arch.regs .sp-2).toNat) :
    FullImageGcRecursiveEntry image (fullImageGcFreshCallReturned profiles before).bus.machine.arch
      h mark base next root 315 := by
  have stageStore := fullImageDataStack_stagedHeap_store heap layout (before.bus.machine.arch.ip+3)
  have stage : SectorLisp.X86.StagedHeap
      (fullImageGcFreshCallReturned profiles before).bus.machine.arch h mark base next := by
    apply SectorLisp.X86.stagedHeap_frame stageStore <;> rfl
  obtain ⟨runtimeOut,codeOut,dataOut⟩ := fullCompile_gc_fresh_call_returned_byte_views
    profiles before compiled runtime code data layout floor
  have entered := fullImageGc_fresh_call_returned_entry profiles before entry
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
theorem fullCompile_gc_fresh_call_event_recursive_entry {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 312)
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
    (entry : before.bus.machine.arch.ip = 312)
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
      FullImageGcRecursiveEntry image out.bus.machine.arch h mark base nextHeap root 315 ∧
      out.bus.machine.prefetch.bytes = [] ∧ out.bus.machine.prefetch.nextOffset = 304 ∧
      out.world = out.bus.machine.arch.memory ∧ out.inputs = before.inputs ∧
      out.bus.machine.busOwner = .cpu ∧ out.bus.machine.mode = .running ∧
      out.previousReset = false ∧ out.phase = .boundary ∧ out.bus.cycleActive = false ∧
      out.bus.acknowledge = none ∧ out.bus.machine.locked = false ∧
      out.bus.machine.pending.nmi = false ∧ out.bus.machine.arch.flags.trap = false ∧
      BusControl.grantDecision out.bus out.inputs.hold = none ∧
      InterruptControl.chooseBoundary out.bus.machine.arch.flags out.bus.machine.pending
        out.bus.machine.recognition out.inputs.intr = .executeNext := by
  refine ⟨fullImageGcFreshCallReturned profiles before,
    .ordinary (.instruction (fullImageGcFreshCallEvents before.bus.machine)
      (fullImageGcReadEpochEvents (fullImageGcFreshCallBeats before.bus.machine.arch))
      (fullImageGcFreshCallBeats before.bus.machine.arch) before.inputs),
    fullCompile_gc_fresh_call_event_step profiles haltProfile waitProfile compiled runtime cs fresh next owner
      platform coherent running noReset previousReset boundary idle noAcknowledge decision noGrant,
    fullCompile_gc_fresh_call_returned_core profiles before compiled runtime cs entry,
    fullCompile_gc_fresh_call_recursive_entry profiles before compiled runtime code data cs entry heap
      rootWord rootBound markWord layout floor,
    rfl,(fullImageGc_fresh_call_returned_entry profiles before entry).2.1,rfl,rfl,?_,rfl,?_,?_,?_,?_,rfl,?_,?_,
    fullImageGcFreshCallReturned_noGrant profiles before unlocked noGrant,
    fullImageGcFreshCallReturned_decision profiles before noNmi noIntr noTrap⟩
  · exact owner
  · exact previousReset
  · exact boundary
  · exact idle
  · exact noAcknowledge
  · exact noNmi
  · exact noTrap

end SlispCompiler.Correctness
