import SlispCompiler.Correctness.FullImageConsHeapTailEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImageCons_heap_tail_returned_arch (kind : FullImageConsHeapTailKind)
    (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory) :
    (fullImageConsHeapTailReturned kind profiles target before).bus.machine.arch =
      fullImageConsHeapTailArch kind before.bus.machine.arch := by
  exact Retirement.finish_keeps_actual_arch kind.instruction before.bus.machine
    { (fullImageConsHeapTailData kind target before).bus.machine with arch := fullImageConsHeapTailArch kind before.bus.machine.arch }
    .completed profiles.trapSampling

theorem fullImageCons_heap_tail_returned_frame (kind : FullImageConsHeapTailKind)
    (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory) :
    (fullImageConsHeapTailReturned kind profiles target before).bus.machine.arch.regs = before.bus.machine.arch.regs ∧
    (fullImageConsHeapTailReturned kind profiles target before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageConsHeapTailReturned kind profiles target before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageConsHeapTailReturned kind profiles target before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageConsHeapTailReturned kind profiles target before).world = before.bus.machine.arch.memory ∧
    (fullImageConsHeapTailReturned kind profiles target before).inputs = before.inputs := by
  have arch := fullImageCons_heap_tail_returned_arch kind profiles target before
  refine ⟨?_,?_,?_,?_,rfl,rfl⟩ <;> rw [arch] <;> cases kind <;> rfl

theorem fullCompile_cons_heap_tail_returned_core {text : String} {image : Image} {target start : Nat}
    (kind : FullImageConsHeapTailKind) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target) (location : start = target+12)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (start+kind.offset)) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageConsHeapTailReturned kind profiles start before).bus.machine.arch := by
  rw [fullImageCons_heap_tail_returned_arch,fullImageCons_heap_tail_arch]
  obtain ⟨chosen,overflow,chosenFound,overflowFound,baseBound,bytes⟩ := fullCompile_nativeConsHeapBranchCode compiled
  have same : chosen = target := by rw [found] at chosenFound;exact Except.ok.inj chosenFound.symm
  subst chosen
  have loaded := nativeConsHeapBranchLoaded_of_code baseBound bytes code
  cases kind with
  | branch =>
      exact nativeCons_heapBranch_step loaded cs (by
        change before.bus.machine.arch.ip = BitVec.ofNat 16 (target+12+4)
        simpa only [location,FullImageConsHeapTailKind.offset] using entry)
  | skip =>
      exact nativeCons_heapSkip_step (nativeConsHeapSkipLoaded_of_branch loaded) cs (by
        change before.bus.machine.arch.ip = BitVec.ofNat 16 (target+12+6)
        simpa only [location,FullImageConsHeapTailKind.offset] using entry)

theorem fullImageCons_heap_tail_returned_control (kind : FullImageConsHeapTailKind)
    (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory) :
    (fullImageConsHeapTailReturned kind profiles target before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageConsHeapTailReturned kind profiles target before).bus.machine.mode = .running ∧
    (fullImageConsHeapTailReturned kind profiles target before).previousReset = before.previousReset ∧
    (fullImageConsHeapTailReturned kind profiles target before).phase = before.phase ∧
    (fullImageConsHeapTailReturned kind profiles target before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageConsHeapTailReturned kind profiles target before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageConsHeapTailReturned kind profiles target before).bus.machine.locked = false ∧
    (fullImageConsHeapTailReturned kind profiles target before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := by
  cases kind <;> by_cases even : target % 2 = 0 <;> cases carry : before.bus.machine.arch.flags.carry <;> cases zero : before.bus.machine.arch.flags.zero
  all_goals
    simp [fullImageConsHeapTailReturned,InputControl.afterInstruction,fullImageConsHeapTailRetired,ExecutionPhases.retire,
      fullImageConsHeapTailData,ExecutionPhases.begin,fullImageConsHeapTailConsumed,even,FullImageConsHeapTailKind.instruction,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.completedMode,ControlFlow.conditionHolds,carry,zero,
      Prefetch.reinitialize,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,fullImageGcPairConsumed,fullImageFreshTripleConsumed]

theorem fullImageCons_heap_tail_returned_stack_word (kind : FullImageConsHeapTailKind)
    (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory) (offset : Word) :
    SectorLisp.X86.loadWord (fullImageConsHeapTailReturned kind profiles target before).bus.machine.arch .ss offset =
      SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
  obtain ⟨_,segments,memory,_⟩ := fullImageCons_heap_tail_returned_frame kind profiles target before
  simp only [SectorLisp.X86.loadWord,segments,memory]

theorem fullImageCons_heap_tail_returned_return_word (kind : FullImageConsHeapTailKind)
    (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory) :
    SectorLisp.X86.loadWord (fullImageConsHeapTailReturned kind profiles target before).bus.machine.arch .ss
      ((fullImageConsHeapTailReturned kind profiles target before).bus.machine.arch.regs .sp) =
        SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
  obtain ⟨regs,segments,memory,_⟩ := fullImageCons_heap_tail_returned_frame kind profiles target before
  simp only [SectorLisp.X86.loadWord,regs,segments,memory]

theorem fullImageCons_heap_branch_returned_queue (profiles : ExecutionData.Profiles)
    (target : Nat) (before : InputControl.State Memory) (notAbove : before.bus.machine.arch.flags.carry = true ∨ before.bus.machine.arch.flags.zero = true) :
    (fullImageConsHeapTailReturned .branch profiles target before).bus.machine.prefetch.bytes =
      (if target % 2 = 0 then [] else [0xe9]) ∧
    (fullImageConsHeapTailReturned .branch profiles target before).bus.machine.prefetch.nextOffset =
      BitVec.ofNat 16 (target+(if target % 2 = 0 then 6 else 7)) := by
  have queue : (fullImageConsHeapTailReturned .branch profiles target before).bus.machine.prefetch =
      (fullImageConsHeapTailConsumed .branch before.bus.machine target).prefetch := by
    exact Retirement.untaken_jump_keeps_queue before.bus.machine
      { (fullImageConsHeapTailData .branch target before).bus.machine with
        arch := fullImageConsHeapTailArch .branch before.bus.machine.arch } .a 3 .completed profiles.trapSampling (by
      rcases notAbove with h | h <;> simp [ControlFlow.conditionHolds,h])
  rw [queue]
  by_cases even : target % 2 = 0
  · simp only [fullImageConsHeapTailConsumed,even,ite_true]
    exact ⟨rfl,(BitVec.ofNat_add_ofNat (target+4) 2).trans (congrArg (BitVec.ofNat 16) (by omega))⟩
  · simp only [fullImageConsHeapTailConsumed,even,ite_false]
    exact ⟨rfl,(BitVec.ofNat_add_ofNat (target+5) 2).trans (congrArg (BitVec.ofNat 16) (by omega))⟩

theorem fullImageCons_heap_branch_returned_ip (profiles : ExecutionData.Profiles)
    (target : Nat) (before : InputControl.State Memory)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+4))
    (notAbove : before.bus.machine.arch.flags.carry = true ∨ before.bus.machine.arch.flags.zero = true) :
    (fullImageConsHeapTailReturned .branch profiles target before).bus.machine.arch.ip = BitVec.ofNat 16 (target+6) := by
  have condition : ControlFlow.conditionHolds before.bus.machine.arch.flags .a = false := by
    rcases notAbove with h | h <;> simp [ControlFlow.conditionHolds,h]
  rw [fullImageCons_heap_tail_returned_arch]
  change (ControlFlow.conditionalData before.bus.machine.arch .a 3 2).ip = _
  simp only [ControlFlow.conditionalData,ControlFlow.branchTaken,condition,Bool.false_eq_true,
    ite_false,SectorLisp.X86.setIp,ControlFlow.nextIP,entry]
  exact (BitVec.ofNat_add_ofNat (target+4) 2).trans (congrArg (BitVec.ofNat 16) (by omega))

theorem fullImageCons_heap_skip_returned_queue (profiles : ExecutionData.Profiles)
    (target : Nat) (before : InputControl.State Memory) :
    (fullImageConsHeapTailReturned .skip profiles target before).bus.machine.prefetch.bytes = [] ∧
    (fullImageConsHeapTailReturned .skip profiles target before).bus.machine.prefetch.nextOffset =
      before.bus.machine.arch.ip+3+3 := ⟨rfl,rfl⟩

theorem fullImageCons_heap_skip_returned_ip (profiles : ExecutionData.Profiles)
    (target : Nat) (before : InputControl.State Memory)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+6)) :
    (fullImageConsHeapTailReturned .skip profiles target before).bus.machine.arch.ip = BitVec.ofNat 16 (target+12) := by
  rw [fullImageCons_heap_tail_returned_arch]
  change before.bus.machine.arch.ip+3+3 = _
  rw [entry,BitVec.add_assoc]
  exact (BitVec.ofNat_add_ofNat (target+6) 6).trans (congrArg (BitVec.ofNat 16) (by omega))

theorem fullImageCons_heap_tail_returned_decision (kind : FullImageConsHeapTailKind)
    (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageConsHeapTailReturned kind profiles target before).bus.machine.arch.flags
      (fullImageConsHeapTailReturned kind profiles target before).bus.machine.pending
      (fullImageConsHeapTailReturned kind profiles target before).bus.machine.recognition
      (fullImageConsHeapTailReturned kind profiles target before).inputs.intr = .executeNext := by
  cases kind <;> by_cases even : target % 2 = 0 <;> cases carry : before.bus.machine.arch.flags.carry <;> cases zero : before.bus.machine.arch.flags.zero
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [fullImageConsHeapTailReturned,InputControl.afterInstruction,fullImageConsHeapTailRetired,ExecutionPhases.retire,
        fullImageConsHeapTailData,ExecutionPhases.begin,fullImageConsHeapTailConsumed,even,FullImageConsHeapTailKind.instruction,
        fullImageConsHeapTailArch,ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,carry,zero,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,Retirement.windowFor,
        Prefetch.reinitialize,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,fullImageGcPairConsumed,fullImageFreshTripleConsumed,
        SectorLisp.X86.setIp,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageCons_heap_tail_returned_noGrant (kind : FullImageConsHeapTailKind)
    (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageConsHeapTailReturned kind profiles target before).bus
      (fullImageConsHeapTailReturned kind profiles target before).inputs.hold = none := by
  cases kind <;> by_cases even : target % 2 = 0 <;> cases carry : before.bus.machine.arch.flags.carry <;> cases zero : before.bus.machine.arch.flags.zero
  all_goals
    simpa [BusControl.grantDecision,fullImageConsHeapTailReturned,InputControl.afterInstruction,fullImageConsHeapTailRetired,
      ExecutionPhases.retire,fullImageConsHeapTailData,ExecutionPhases.begin,fullImageConsHeapTailConsumed,even,
      FullImageConsHeapTailKind.instruction,Retirement.finishData,Retirement.needsQueueReset,ControlFlow.conditionHolds,carry,zero,
      Prefetch.reinitialize,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,fullImageGcPairConsumed,fullImageFreshTripleConsumed,unlocked]
      using noGrant

end SlispCompiler.Correctness
