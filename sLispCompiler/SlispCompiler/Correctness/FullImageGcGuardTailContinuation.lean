import SlispCompiler.Correctness.FullImageGcGuardTailEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImageGc_guard_tail_returned_arch (kind : FullImageGcGuardTailKind)
    (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory) :
    (fullImageGcGuardTailReturned kind profiles target before).bus.machine.arch =
      fullImageGcGuardTailArch kind before.bus.machine.arch := by
  exact Retirement.finish_keeps_actual_arch kind.instruction before.bus.machine
    { (fullImageGcGuardTailData kind target before).bus.machine with arch := fullImageGcGuardTailArch kind before.bus.machine.arch }
    .completed profiles.trapSampling

theorem fullImageGc_guard_tail_returned_frame (kind : FullImageGcGuardTailKind)
    (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory) :
    (fullImageGcGuardTailReturned kind profiles target before).bus.machine.arch.regs = before.bus.machine.arch.regs ∧
    (fullImageGcGuardTailReturned kind profiles target before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageGcGuardTailReturned kind profiles target before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageGcGuardTailReturned kind profiles target before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageGcGuardTailReturned kind profiles target before).world = before.bus.machine.arch.memory ∧
    (fullImageGcGuardTailReturned kind profiles target before).inputs = before.inputs := by
  have arch := fullImageGc_guard_tail_returned_arch kind profiles target before
  refine ⟨?_,?_,?_,?_,rfl,rfl⟩ <;> rw [arch] <;> cases kind <;> rfl

theorem fullCompile_gc_guard_tail_returned_core {text : String} {image : Image} {target : Nat}
    (kind : FullImageGcGuardTailKind) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+kind.offset)) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcGuardTailReturned kind profiles target before).bus.machine.arch := by
  rw [fullImageGc_guard_tail_returned_arch,fullImageGc_guard_tail_arch]
  obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativeGcStackGuardCode compiled
  have same : selected = target := by rw [found] at selectedFound; exact Except.ok.inj selectedFound.symm
  subst selected
  cases kind with
  | branch =>
      have six := congrArg (List.take 6) bytes
      simp only [List.take_take] at six
      exact nativeCons_label6_guardBranch_step (nativeConsGuardBranchLoaded_of_code baseBound six code) cs entry
  | skip =>
      have skip := congrArg (fun bytes => (bytes.drop 6).take 3) bytes
      simp only [List.drop_take,List.take_take,List.drop_drop] at skip
      exact nativeCons_guardSkip_step (nativeConsGuardSkipLoaded_of_code baseBound skip code) cs entry

theorem fullImageGc_guard_tail_returned_control (kind : FullImageGcGuardTailKind)
    (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory) :
    (fullImageGcGuardTailReturned kind profiles target before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageGcGuardTailReturned kind profiles target before).bus.machine.mode = .running ∧
    (fullImageGcGuardTailReturned kind profiles target before).previousReset = before.previousReset ∧
    (fullImageGcGuardTailReturned kind profiles target before).phase = before.phase ∧
    (fullImageGcGuardTailReturned kind profiles target before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageGcGuardTailReturned kind profiles target before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageGcGuardTailReturned kind profiles target before).bus.machine.locked = false ∧
    (fullImageGcGuardTailReturned kind profiles target before).bus.machine.pending.nmi = before.bus.machine.pending.nmi := by
  cases kind <;> by_cases even : target % 2 = 0 <;> cases carry : before.bus.machine.arch.flags.carry
  all_goals
    simp [fullImageGcGuardTailReturned,InputControl.afterInstruction,fullImageGcGuardTailRetired,ExecutionPhases.retire,
      fullImageGcGuardTailData,ExecutionPhases.begin,fullImageGcGuardTailConsumed,even,FullImageGcGuardTailKind.instruction,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.completedMode,ControlFlow.conditionHolds,carry,
      Prefetch.reinitialize,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,fullImageGcPairConsumed,fullImageFreshTripleConsumed]

theorem fullImageGc_guard_tail_returned_stack_word (kind : FullImageGcGuardTailKind)
    (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory) (offset : Word) :
    SectorLisp.X86.loadWord (fullImageGcGuardTailReturned kind profiles target before).bus.machine.arch .ss offset =
      SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
  obtain ⟨_,segments,memory,_⟩ := fullImageGc_guard_tail_returned_frame kind profiles target before
  simp only [SectorLisp.X86.loadWord,segments,memory]

theorem fullImageGc_guard_tail_returned_return_word (kind : FullImageGcGuardTailKind)
    (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory) :
    SectorLisp.X86.loadWord (fullImageGcGuardTailReturned kind profiles target before).bus.machine.arch .ss
      ((fullImageGcGuardTailReturned kind profiles target before).bus.machine.arch.regs .sp) =
        SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
  obtain ⟨regs,segments,memory,_⟩ := fullImageGc_guard_tail_returned_frame kind profiles target before
  simp only [SectorLisp.X86.loadWord,regs,segments,memory]

theorem fullImageGc_guard_branch_returned_queue (profiles : ExecutionData.Profiles)
    (target : Nat) (before : InputControl.State Memory) (noCarry : before.bus.machine.arch.flags.carry = false) :
    (fullImageGcGuardTailReturned .branch profiles target before).bus.machine.prefetch.bytes =
      (if target % 2 = 0 then [] else [0xe9]) ∧
    (fullImageGcGuardTailReturned .branch profiles target before).bus.machine.prefetch.nextOffset =
      BitVec.ofNat 16 (target+(if target % 2 = 0 then 6 else 7)) := by
  have queue : (fullImageGcGuardTailReturned .branch profiles target before).bus.machine.prefetch =
      (fullImageGcGuardTailConsumed .branch before.bus.machine target).prefetch := by
    exact Retirement.untaken_jump_keeps_queue before.bus.machine
      { (fullImageGcGuardTailData .branch target before).bus.machine with
        arch := fullImageGcGuardTailArch .branch before.bus.machine.arch } .b 3 .completed profiles.trapSampling noCarry
  rw [queue]
  by_cases even : target % 2 = 0
  · simp only [fullImageGcGuardTailConsumed,even,ite_true]
    exact ⟨rfl,(BitVec.ofNat_add_ofNat (target+4) 2).trans (congrArg (BitVec.ofNat 16) (by omega))⟩
  · simp only [fullImageGcGuardTailConsumed,even,ite_false]
    exact ⟨rfl,(BitVec.ofNat_add_ofNat (target+5) 2).trans (congrArg (BitVec.ofNat 16) (by omega))⟩

theorem fullImageGc_guard_branch_returned_ip (profiles : ExecutionData.Profiles)
    (target : Nat) (before : InputControl.State Memory)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+4))
    (noCarry : before.bus.machine.arch.flags.carry = false) :
    (fullImageGcGuardTailReturned .branch profiles target before).bus.machine.arch.ip = BitVec.ofNat 16 (target+6) := by
  rw [fullImageGc_guard_tail_returned_arch]
  change (ControlFlow.conditionalData before.bus.machine.arch .b 3 2).ip = _
  simp only [ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,noCarry,Bool.false_eq_true,
    ite_false,SectorLisp.X86.setIp,ControlFlow.nextIP,entry]
  exact (BitVec.ofNat_add_ofNat (target+4) 2).trans (congrArg (BitVec.ofNat 16) (by omega))

theorem fullImageGc_guard_skip_returned_queue (profiles : ExecutionData.Profiles)
    (target : Nat) (before : InputControl.State Memory) :
    (fullImageGcGuardTailReturned .skip profiles target before).bus.machine.prefetch.bytes = [] ∧
    (fullImageGcGuardTailReturned .skip profiles target before).bus.machine.prefetch.nextOffset =
      before.bus.machine.arch.ip+3+3 := ⟨rfl,rfl⟩

theorem fullImageGc_guard_skip_returned_ip (profiles : ExecutionData.Profiles)
    (target : Nat) (before : InputControl.State Memory)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+6)) :
    (fullImageGcGuardTailReturned .skip profiles target before).bus.machine.arch.ip = BitVec.ofNat 16 (target+12) := by
  rw [fullImageGc_guard_tail_returned_arch]
  change before.bus.machine.arch.ip+3+3 = _
  rw [entry,BitVec.add_assoc]
  exact (BitVec.ofNat_add_ofNat (target+6) 6).trans (congrArg (BitVec.ofNat 16) (by omega))

theorem fullImageGc_guard_tail_returned_decision (kind : FullImageGcGuardTailKind)
    (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageGcGuardTailReturned kind profiles target before).bus.machine.arch.flags
      (fullImageGcGuardTailReturned kind profiles target before).bus.machine.pending
      (fullImageGcGuardTailReturned kind profiles target before).bus.machine.recognition
      (fullImageGcGuardTailReturned kind profiles target before).inputs.intr = .executeNext := by
  cases kind <;> by_cases even : target % 2 = 0 <;> cases carry : before.bus.machine.arch.flags.carry
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [fullImageGcGuardTailReturned,InputControl.afterInstruction,fullImageGcGuardTailRetired,ExecutionPhases.retire,
        fullImageGcGuardTailData,ExecutionPhases.begin,fullImageGcGuardTailConsumed,even,FullImageGcGuardTailKind.instruction,
        fullImageGcGuardTailArch,ControlFlow.conditionalData,ControlFlow.branchTaken,ControlFlow.conditionHolds,carry,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,Retirement.windowFor,
        Prefetch.reinitialize,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,fullImageGcPairConsumed,fullImageFreshTripleConsumed,
        SectorLisp.X86.setIp,InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageGc_guard_tail_returned_noGrant (kind : FullImageGcGuardTailKind)
    (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcGuardTailReturned kind profiles target before).bus
      (fullImageGcGuardTailReturned kind profiles target before).inputs.hold = none := by
  cases kind <;> by_cases even : target % 2 = 0 <;> cases carry : before.bus.machine.arch.flags.carry
  all_goals
    simpa [BusControl.grantDecision,fullImageGcGuardTailReturned,InputControl.afterInstruction,fullImageGcGuardTailRetired,
      ExecutionPhases.retire,fullImageGcGuardTailData,ExecutionPhases.begin,fullImageGcGuardTailConsumed,even,
      FullImageGcGuardTailKind.instruction,Retirement.finishData,Retirement.needsQueueReset,ControlFlow.conditionHolds,carry,
      Prefetch.reinitialize,ExecutionData.beginInstruction,fullImageFreshTwoConsumed,fullImageGcPairConsumed,fullImageFreshTripleConsumed,unlocked]
      using noGrant

end SlispCompiler.Correctness
