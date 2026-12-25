import SlispCompiler.Correctness.FullImageGcDiCmpEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImageGc_di_cmp_returned_control (profiles : ExecutionData.Profiles)
    (target : Nat) (before : InputControl.State Memory) :
    (fullImageGcDiCmpReturned profiles target before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageGcDiCmpReturned profiles target before).bus.machine.mode = .running ∧
    (fullImageGcDiCmpReturned profiles target before).previousReset = before.previousReset ∧
    (fullImageGcDiCmpReturned profiles target before).phase = before.phase ∧
    (fullImageGcDiCmpReturned profiles target before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageGcDiCmpReturned profiles target before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageGcDiCmpReturned profiles target before).bus.machine.locked = false ∧
    (fullImageGcDiCmpReturned profiles target before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageGcDiCmpReturned profiles target before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  unfold fullImageGcDiCmpReturned fullImageGcDiCmpRetired fullImageGcDiCmpData fullImageGcDiCmpConsumed
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImageGc_di_cmp_returned_stack_word (profiles : ExecutionData.Profiles)
    (target : Nat) (before : InputControl.State Memory) (offset : Word) :
    SectorLisp.X86.loadWord (fullImageGcDiCmpReturned profiles target before).bus.machine.arch .ss offset =
      SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
  obtain ⟨_,_,_,segments,memory,_⟩ := fullImageGc_di_cmp_returned_frame profiles target before
  simp only [SectorLisp.X86.loadWord,segments,memory]


theorem fullImageGc_di_cmp_returned_decision (profiles : ExecutionData.Profiles)
    (target : Nat) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageGcDiCmpReturned profiles target before).bus.machine.arch.flags
      (fullImageGcDiCmpReturned profiles target before).bus.machine.pending
      (fullImageGcDiCmpReturned profiles target before).bus.machine.recognition
      (fullImageGcDiCmpReturned profiles target before).inputs.intr = .executeNext := by
  unfold fullImageGcDiCmpReturned fullImageGcDiCmpRetired fullImageGcDiCmpData fullImageGcDiCmpConsumed
  split
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,fullImageGcDiCmpDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageGcDiCmpArch,ExecutionData.advance,
        ArithmeticBus.flagged,OperandBus.refresh,Arithmetic.aluFlags,Arithmetic.carryFlags,
        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImageGc_di_cmp_returned_noGrant (profiles : ExecutionData.Profiles)
    (target : Nat) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcDiCmpReturned profiles target before).bus
      (fullImageGcDiCmpReturned profiles target before).inputs.hold = none := by
  unfold fullImageGcDiCmpReturned fullImageGcDiCmpRetired fullImageGcDiCmpData fullImageGcDiCmpConsumed
  split <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageGcDiCmpDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshTwoConsumed,fullImageFreshOddPairConsumed,fullImageGcPairConsumed,unlocked] using noGrant

/-- The odd-entry queue contains the actual fifth compiler byte,72. An even
entry consumes the entire queue. Neither branch assumes a queued opcode. -/
theorem fullImageGc_di_cmp_returned_return_word (profiles : ExecutionData.Profiles)
    (target : Nat) (before : InputControl.State Memory) :
    SectorLisp.X86.loadWord (fullImageGcDiCmpReturned profiles target before).bus.machine.arch .ss
      ((fullImageGcDiCmpReturned profiles target before).bus.machine.arch.regs .sp) =
        SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
  obtain ⟨_,_,regs,segments,memory,_⟩ := fullImageGc_di_cmp_returned_frame profiles target before
  simp only [SectorLisp.X86.loadWord,regs,segments,memory]

theorem fullImageGc_di_entry_segments (st : ArchitecturalState) (target : Nat) :
    (fullImageGcGuardAfterSkip st target).segments = st.segments := by
  change (fullImageGcGuardAfterBranch st target).segments = st.segments
  change (SectorLisp.X86.RuntimeCore.execute false nativeConsGuardBranchInstruction 2
    (fullImageGcGuardAfterCmp st target)).segments = st.segments
  rw [nativeCons_guardBranch_segments]
  change (SectorLisp.X86.RuntimeCore.execute false nativeConsCmpInstruction 4
    (fullImageGcPatchAfter st target)).segments = st.segments
  rw [nativeCons_cmp_segments]
  rfl

end SlispCompiler.Correctness
