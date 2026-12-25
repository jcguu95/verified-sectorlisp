import SlispCompiler.Correctness.FullImageGcCallFreshEntry

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcCallAddress (before : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (before.segments .ss) (before.regs .sp-2)

def fullImageGcCallWorld (before : ArchitecturalState) : Memory :=
  SectorLisp.X86.write16 before.memory (fullImageGcCallAddress before) (before.ip+3)

def fullImageGcCallBeats (before : ArchitecturalState) : List BusAccess.Beat :=
  fullImageRamWriteBeats (fullImageGcCallAddress before) (before.ip+3)

def fullImageGcCallArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.callRelative 0xff69) 3 before

/-- The saved word is the decoded next IP, derived from length three. -/
theorem fullImageGc_call_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 3 fullImageGcCallDecoded.instruction
      before before.memory (fullImageGcCallBeats before) (fullImageGcCallArch before)
      (fullImageGcCallWorld before) := by
  let prepared := CallBus.prepare before (before.ip+3)
  let pushed := StackBus.afterPush OperandBus.ramPlatform prepared (fullImageGcCallWorld before)
  have push : StackBus.PushWord OperandBus.ramPlatform prepared before.memory (before.ip+3)
      (fullImageGcCallBeats before) pushed (fullImageGcCallWorld before) :=
    StackBus.PushWord.bus prepared before.memory (fullImageGcCallWorld before) (before.ip+3)
      (fullImageGcCallBeats before) rfl
      (fullImageRam_writeWord before.memory (fullImageGcCallAddress before) (before.ip+3))
  have data := CallBus.Action.nearDirect (selected := none) before pushed before.memory (fullImageGcCallWorld before)
    0xff69 (fullImageGcCallBeats before) push
  simpa [fullImageGcCallDecoded,fullImageGcCallArch,pushed,prepared,StackBus.afterPush,
    CallBus.prepare,OperandBus.ramPlatform,SectorLisp.X86.execute,SectorLisp.X86.setReg,
    SectorLisp.X86.setIp,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,fullImageGcCallWorld,fullImageGcCallAddress,
    ControlFlow.nextIP] using
    (ExecutionData.Action.call (profiles := profiles) (selected := none) (length := 3) _ _ _ _ _ _ data)

def fullImageGcCallData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageGcCallConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageGcCallWritten (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ⟨.data,ExecutionPhases.refreshed OperandBus.ramPlatform (fullImageGcCallData before).bus
    (fullImageGcCallWorld before.bus.machine.arch),fullImageGcCallWorld before.bus.machine.arch⟩

def fullImageGcCallRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageGcCallDecoded.instruction before.bus.machine
    (fullImageGcCallWritten before) (fullImageGcCallArch before.bus.machine.arch)

def fullImageGcCallReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageGcCallRetired profiles before) before.inputs

/-- Real fetch, stack write epochs and CALL retirement share one witness.
No completed history or expected stack word is supplied as an assumption. -/
theorem fullCompile_gc_call_event_step {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 452)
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
      (.ordinary (.instruction (fullImageGcCallEvents before.bus.machine)
        (fullImageGcReadEpochEvents (fullImageGcCallBeats before.bus.machine.arch))
        (fullImageGcCallBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageGcCallReturned profiles before)) := by
  let parsed := fullCompile_gc_call_fresh_parsed compiled runtime cs fresh next owner
  have dataGrant : BusControl.grantDecision (fullImageGcCallData before).bus before.inputs.hold = none := by
    simpa [fullImageGcCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,
      ExecutionData.hasLock,fullImageGcCallConsumed,BusControl.grantDecision] using noGrant
  have history := fullImageRam_write_epoch (before := fullImageGcCallData before)
    (inputs := before.inputs) (fullImageGcCallAddress before.bus.machine.arch)
    (before.bus.machine.arch.ip+3) rfl noReset owner idle dataGrant
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events
      (fullImageGcReadEpochEvents (fullImageGcCallBeats before.bus.machine.arch))
      (fullImageGcCallBeats before.bus.machine.arch)
      (fullImageGcCallRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _
      parsed idle noAcknowledge none _ (fullImageGcCallWritten before)
      (fullImageGcCallArch before.bus.machine.arch) rfl history
      (fullImageGc_call_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events _ _
      (fullImageGcCallRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImageGc_call_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageGcCallReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImageGcCallReturned profiles before).bus.machine.prefetch.nextOffset = before.bus.machine.arch.ip+3+0xff69 ∧
    (fullImageGcCallReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+3+0xff69 ∧
    (fullImageGcCallReturned profiles before).bus.machine.arch.regs .sp = before.bus.machine.arch.regs .sp-2 ∧
    (fullImageGcCallReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageGcCallReturned profiles before).bus.machine.arch.memory = fullImageGcCallWorld before.bus.machine.arch ∧
    (fullImageGcCallReturned profiles before).world = fullImageGcCallWorld before.bus.machine.arch ∧
    (fullImageGcCallReturned profiles before).inputs = before.inputs ∧
    (fullImageGcCallReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullCompile_gc_call_returned_core {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 452) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcCallReturned profiles before).bus.machine.arch := by
  exact fullImageGcOriginal_core_step
    (fullCompile_gcCall_originalWindow compiled runtime (offset := 452) (by decide) (by decide))
    cs entry (by decide) (by decide) (by intro suffix; cases suffix <;> rfl)

/-- The actual post-CALL stack contains raw455 and both execution cursors
point to raw304; none of these values is an input contract. -/
theorem fullImageGc_call_returned_entry (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (entry : before.bus.machine.arch.ip = 452) :
    (fullImageGcCallReturned profiles before).bus.machine.arch.ip = 304 ∧
    (fullImageGcCallReturned profiles before).bus.machine.prefetch.nextOffset = 304 ∧
    SectorLisp.X86.loadWord (fullImageGcCallReturned profiles before).bus.machine.arch .ss
      ((fullImageGcCallReturned profiles before).bus.machine.arch.regs .sp) = 455 := by
  refine ⟨?_,?_,?_⟩
  · change before.bus.machine.arch.ip+3+0xff69 = 304
    rw [entry]; rfl
  · change before.bus.machine.arch.ip+3+0xff69 = 304
    rw [entry]; rfl
  · change SectorLisp.X86.read16 (fullImageGcCallWorld before.bus.machine.arch)
      (fullImageGcCallAddress before.bus.machine.arch) = 455
    rw [fullImageGcCallWorld,SectorLisp.X86.write16_at,entry]
    rfl

theorem fullImageGcCallReturned_decision (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageGcCallReturned profiles before).bus.machine.arch.flags
      (fullImageGcCallReturned profiles before).bus.machine.pending
      (fullImageGcCallReturned profiles before).bus.machine.recognition
      (fullImageGcCallReturned profiles before).inputs.intr = .executeNext := by
  cases sampling : profiles.trapSampling <;>
    simp [fullImageGcCallReturned,InputControl.afterInstruction,fullImageGcCallRetired,
      ExecutionPhases.retire,fullImageGcCallWritten,ExecutionPhases.refreshed,fullImageGcCallData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcCallConsumed,
      fullImageGcCallDecoded,fullImageGcCallArch,Retirement.finishData,
      Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      Prefetch.reinitialize,SectorLisp.X86.execute,SectorLisp.X86.setReg,SectorLisp.X86.setIp,
      SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,OperandBus.refresh,OperandBus.ramPlatform,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageGcCallReturned_noGrant (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcCallReturned profiles before).bus
      (fullImageGcCallReturned profiles before).inputs.hold = none := by
  simpa [BusControl.grantDecision,fullImageGcCallReturned,InputControl.afterInstruction,
    fullImageGcCallRetired,ExecutionPhases.retire,fullImageGcCallDecoded,Retirement.finishData,
    Retirement.needsQueueReset,Prefetch.reinitialize,fullImageGcCallWritten,ExecutionPhases.refreshed,
    fullImageGcCallData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcCallConsumed,
    OperandBus.refresh,OperandBus.ramPlatform,unlocked] using noGrant

theorem fullImageGc_call_returned_control (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageGcCallReturned profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageGcCallReturned profiles before).bus.machine.mode = .running ∧
    (fullImageGcCallReturned profiles before).previousReset = before.previousReset ∧
    (fullImageGcCallReturned profiles before).phase = before.phase ∧
    (fullImageGcCallReturned profiles before).bus.cycleActive = (fullImageGcCallData before).bus.cycleActive ∧
    (fullImageGcCallReturned profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageGcCallReturned profiles before).bus.machine.locked = false ∧
    (fullImageGcCallReturned profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The same returned state retains every compiler-owned byte view when
its actual stack write lies in the reserved interval. -/
theorem fullCompile_gc_call_returned_byte_views {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2))
    (floor : 4096 ≤ (before.bus.machine.arch.regs .sp-2).toNat) :
    RuntimePatchesLoaded image (fullImageGcCallReturned profiles before).bus.machine.arch ∧
    CodeBytesLoaded image (fullImageGcCallReturned profiles before).bus.machine.arch ∧
    DataBytesLoaded image (fullImageGcCallReturned profiles before).bus.machine.arch := by
  have memory : (fullImageGcCallReturned profiles before).bus.machine.arch.memory =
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
producing the existing recursive raw304 ABI with return address455. -/
theorem fullCompile_gc_call_recursive_entry {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (code : CodeBytesLoaded image before.bus.machine.arch)
    (data : DataBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 452)
    {h : Heap} {mark base next : Nat} {root : Ptr}
    (heap : SectorLisp.X86.StagedHeap before.bus.machine.arch h mark base next)
    (rootWord : before.bus.machine.arch.regs .di = SectorLisp.X86.encodePtr root)
    (rootBound : SectorLisp.X86.PtrInHeap base root)
    (markWord : before.bus.machine.arch.regs .dx = SectorLisp.X86.encodeCell mark)
    (layout : FullImageDataStackWordLayout before.bus.machine.arch (before.bus.machine.arch.regs .sp-2))
    (floor : 4096 ≤ (before.bus.machine.arch.regs .sp-2).toNat) :
    FullImageGcRecursiveEntry image (fullImageGcCallReturned profiles before).bus.machine.arch
      h mark base next root 455 := by
  have stageStore := fullImageDataStack_stagedHeap_store heap layout (before.bus.machine.arch.ip+3)
  have stage : SectorLisp.X86.StagedHeap
      (fullImageGcCallReturned profiles before).bus.machine.arch h mark base next := by
    apply SectorLisp.X86.stagedHeap_frame stageStore <;> rfl
  obtain ⟨runtimeOut,codeOut,dataOut⟩ := fullCompile_gc_call_returned_byte_views
    profiles before compiled runtime code data layout floor
  have entered := fullImageGc_call_returned_entry profiles before entry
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
theorem fullCompile_gc_call_event_recursive_entry {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = 452)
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
    (entry : before.bus.machine.arch.ip = 452)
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
      FullImageGcRecursiveEntry image out.bus.machine.arch h mark base nextHeap root 455 ∧
      out.bus.machine.prefetch.bytes = [] ∧ out.bus.machine.prefetch.nextOffset = 304 ∧
      out.world = out.bus.machine.arch.memory ∧ out.inputs = before.inputs ∧
      out.bus.machine.busOwner = .cpu ∧ out.bus.machine.mode = .running ∧
      out.previousReset = false ∧ out.phase = .boundary ∧ out.bus.cycleActive = false ∧
      out.bus.acknowledge = none ∧ out.bus.machine.locked = false ∧
      out.bus.machine.pending.nmi = false ∧ out.bus.machine.arch.flags.trap = false ∧
      BusControl.grantDecision out.bus out.inputs.hold = none ∧
      InterruptControl.chooseBoundary out.bus.machine.arch.flags out.bus.machine.pending
        out.bus.machine.recognition out.inputs.intr = .executeNext := by
  refine ⟨fullImageGcCallReturned profiles before,
    .ordinary (.instruction (fullImageGcCallEvents before.bus.machine)
      (fullImageGcReadEpochEvents (fullImageGcCallBeats before.bus.machine.arch))
      (fullImageGcCallBeats before.bus.machine.arch) before.inputs),
    fullCompile_gc_call_event_step profiles haltProfile waitProfile compiled runtime cs fresh next owner
      platform coherent running noReset previousReset boundary idle noAcknowledge decision noGrant,
    fullCompile_gc_call_returned_core profiles before compiled runtime cs entry,
    fullCompile_gc_call_recursive_entry profiles before compiled runtime code data cs entry heap
      rootWord rootBound markWord layout floor,
    rfl,(fullImageGc_call_returned_entry profiles before entry).2.1,rfl,rfl,?_,rfl,?_,?_,?_,?_,rfl,?_,?_,
    fullImageGcCallReturned_noGrant profiles before unlocked noGrant,
    fullImageGcCallReturned_decision profiles before noNmi noIntr noTrap⟩
  · exact owner
  · exact previousReset
  · exact boundary
  · exact idle
  · exact noAcknowledge
  · exact noNmi
  · exact noTrap

end SlispCompiler.Correctness
