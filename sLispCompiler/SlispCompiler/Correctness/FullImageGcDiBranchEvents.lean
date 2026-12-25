import SlispCompiler.Correctness.FullImageGcDiBranchParse
import SlispCompiler.Correctness.FullImageGcDiCmpContinuation

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullCompile_gc_di_branch_event_step {text : String} {image : Image} {target : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (queue : before.bus.machine.prefetch.bytes = if target % 2 = 0 then [] else [0x72])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (target+(if target % 2 = 0 then 14 else 15)))
    (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageGcGuardTailFetchEvents .branch before.bus.machine (target+10)) [] [] before.inputs))
      (.ordinary (fullImageGcDiBranchReturned profiles target before)) := by
  let parsed := fullCompile_gc_di_branch_parsed compiled code cs found queue next owner
  have dataArch : (fullImageGcGuardTailData .branch (target+10) before).bus.machine.arch = before.bus.machine.arch := by
    simp only [fullImageGcGuardTailData,fullImageGcGuardTailConsumed]
    split <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageGcGuardTailRetired .branch profiles (target+10) before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageGcGuardTailData .branch (target+10) before) (fullImageGcGuardTailArch .branch before.bus.machine.arch)
      rfl (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 (.conditionalJump .b 3)
          (fullImageGcGuardTailData .branch (target+10) before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImageGc_guard_tail_action .branch profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageGcGuardTailRetired .branch profiles (target+10) before) before.inputs canOperate boundary running decision epoch)

theorem fullCompile_gc_di_branch_returned_core {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target) (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+14)) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch (fullImageGcDiBranchReturned profiles target before).bus.machine.arch := by
  unfold fullImageGcDiBranchReturned
  rw [fullImageGc_guard_tail_returned_arch,fullImageGc_guard_tail_arch]
  obtain ⟨selected,oldTarget,selectedFound,oldFound,baseBound,bytes⟩ := fullCompile_nativeGcDiCode compiled
  have same : selected = target := by rw [found] at selectedFound; exact Except.ok.inj selectedFound.symm
  subst selected
  exact nativeGc_diBranch_step (nativeGcDiCmpBranchLoaded_of_code baseBound bytes code) cs entry

def fullImageGcDiBranchQueue (target : Nat) (carry : Bool) : List Byte :=
  if carry then [] else if target % 2 = 0 then [] else [0xe9]

def fullImageGcDiBranchCursor (target : Nat) (carry : Bool) : Word :=
  BitVec.ofNat 16 (target+(if carry then 19 else if target % 2 = 0 then 16 else 17))

def fullImageGcDiBranchIp (target : Nat) (carry : Bool) : Word :=
  BitVec.ofNat 16 (target+(if carry then 19 else 16))

/-- Taking JC flushes even the real prefetchedE9; not taking it retains that
byte at odd entry. The destination follows actual carry, not a route premise. -/
theorem fullImageGc_di_branch_returned_ip (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+14)) :
    (fullImageGcDiBranchReturned profiles target before).bus.machine.arch.ip =
      fullImageGcDiBranchIp target before.bus.machine.arch.flags.carry := by
  unfold fullImageGcDiBranchReturned
  rw [fullImageGc_guard_tail_returned_arch]
  cases carry : before.bus.machine.arch.flags.carry
  all_goals
    simp only [fullImageGcGuardTailArch,ControlFlow.conditionalData,ControlFlow.branchTaken,
      ControlFlow.conditionHolds,carry,Bool.false_eq_true,ite_false,ite_true,ControlFlow.nextIP,ControlFlow.signedDisplacement,
      SectorLisp.X86.setIp,entry,fullImageGcDiBranchIp]
  · exact (BitVec.ofNat_add_ofNat (target+14) 2).trans (congrArg (BitVec.ofNat 16) (by omega))
  · change (BitVec.ofNat 16 (target+14) : Word)+2+3 = BitVec.ofNat 16 (target+19)
    rw [BitVec.add_assoc]
    exact (BitVec.ofNat_add_ofNat (target+14) 5).trans (congrArg (BitVec.ofNat 16) (by omega))

theorem fullImageGc_di_branch_returned_queue (profiles : ExecutionData.Profiles) (target : Nat) (before : InputControl.State Memory)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 (target+14)) :
    (fullImageGcDiBranchReturned profiles target before).bus.machine.prefetch.bytes =
      fullImageGcDiBranchQueue target before.bus.machine.arch.flags.carry ∧
    (fullImageGcDiBranchReturned profiles target before).bus.machine.prefetch.nextOffset =
      fullImageGcDiBranchCursor target before.bus.machine.arch.flags.carry := by
  cases carry : before.bus.machine.arch.flags.carry
  · have queue := fullImageGc_guard_branch_returned_queue profiles (target+10) before carry
    by_cases even : target % 2 = 0
    all_goals simpa [fullImageGcDiBranchReturned,fullImageGcDiBranchQueue,fullImageGcDiBranchCursor,carry,Nat.add_assoc,Nat.add_mod,even] using queue
  · have queue : (fullImageGcDiBranchReturned profiles target before).bus.machine.prefetch.bytes = [] ∧
        (fullImageGcDiBranchReturned profiles target before).bus.machine.prefetch.nextOffset =
          (fullImageGcDiBranchReturned profiles target before).bus.machine.arch.ip := by
      simp [fullImageGcDiBranchReturned,fullImageGcGuardTailReturned,InputControl.afterInstruction,
        fullImageGcGuardTailRetired,ExecutionPhases.retire,Retirement.finishData,Retirement.needsQueueReset,
        FullImageGcGuardTailKind.instruction,ControlFlow.conditionHolds,carry,Prefetch.reinitialize]
    have ip := fullImageGc_di_branch_returned_ip profiles target before entry
    rw [carry] at ip
    exact ⟨queue.1,queue.2.trans ip⟩

theorem fullImageGc_native_di_cmp_segments (st : ArchitecturalState) :
    (SectorLisp.X86.RuntimeCore.execute false nativeGcDiCmpInstruction 2 st).segments = st.segments := rfl

theorem fullImageGc_di_after_cmp_segments (st : ArchitecturalState) (target : Nat) :
    (fullImageGcDiAfterCmp st target).segments = st.segments := by
  change (SectorLisp.X86.RuntimeCore.execute false nativeGcDiCmpInstruction 2 (fullImageGcGuardAfterSkip st target)).segments = st.segments
  rw [fullImageGc_native_di_cmp_segments,fullImageGc_di_entry_segments]

end SlispCompiler.Correctness
