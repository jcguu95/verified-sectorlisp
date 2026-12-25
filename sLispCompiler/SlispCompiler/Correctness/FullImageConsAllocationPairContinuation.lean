import SlispCompiler.Correctness.FullImageConsAllocationPairEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

theorem fullImageCons_allocation_pair_returned_arch (kind : FullImageConsAllocationPairKind) (queued : Bool) (target : Nat)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.arch = kind.arch before.bus.machine.arch := by
  exact Retirement.finish_keeps_actual_arch kind.instruction before.bus.machine
    { (fullImageConsAllocationPairWritten kind queued target before).bus.machine with arch := kind.arch before.bus.machine.arch }
    .completed profiles.trapSampling

theorem fullImageCons_allocation_pair_returned_frame (kind : FullImageConsAllocationPairKind) (queued : Bool) (target : Nat)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.prefetch =
      (fullImageNativeTwoConsumed queued before.bus.machine (BitVec.ofNat 16 (target+24+kind.offset))).prefetch ∧
    (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.arch.memory = kind.world before.bus.machine.arch ∧
    (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+2 ∧
    (fullImageConsAllocationPairReturned kind queued target profiles before).world = kind.world before.bus.machine.arch ∧
    (fullImageConsAllocationPairReturned kind queued target profiles before).inputs = before.inputs := by
  have memory : (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.arch.memory = kind.world before.bus.machine.arch := by
    rw [fullImageCons_allocation_pair_returned_arch]
    cases kind <;> simp [FullImageConsAllocationPairKind.arch,FullImageConsAllocationPairKind.world,
      fullImageConsStoreArch,fullImageConsStoreInstruction,fullImageConsStoreWorld,fullImageConsStoreAddress,
      fullImageConsStoreReg,fullImageConsStoreEA,operandAddress,effectiveOffset,EA16.defaultSegment,
      nativeConsAllocationFirstStoreInstruction,nativeConsAllocationSecondStoreInstruction,
      SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,
      SectorLisp.X86.execute,SectorLisp.X86.setMemory,SectorLisp.X86.storeWord,SectorLisp.X86.writeOperand,
      SectorLisp.X86.readOperand,SectorLisp.X86.effectiveOffset,SectorLisp.X86.setIp,SectorLisp.X86.setReg]
  refine ⟨?_,?_,?_,memory,?_,?_,?_⟩
  all_goals
    cases kind <;> unfold fullImageConsAllocationPairReturned fullImageConsAllocationPairRetired fullImageConsAllocationPairWritten fullImageConsAllocationPairData fullImageNativeTwoConsumed <;> split <;> rfl

theorem fullImageCons_allocation_pair_returned_regs (kind : FullImageConsAllocationPairKind) (queued : Bool) (target : Nat)
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) (r : SectorLisp.X86.Reg) :
    (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.arch.regs r =
      if kind = .xchg then (if r = .cx then before.bus.machine.arch.regs .di else if r = .di then before.bus.machine.arch.regs .cx else before.bus.machine.arch.regs r)
      else before.bus.machine.arch.regs r := by
  rw [fullImageCons_allocation_pair_returned_arch]
  cases kind <;> cases r <;> rfl

theorem fullImageCons_allocation_pair_returned_control (kind : FullImageConsAllocationPairKind) (queued : Bool) (target : Nat) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory) :
    (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.mode = .running ∧
    (fullImageConsAllocationPairReturned kind queued target profiles before).previousReset = before.previousReset ∧
    (fullImageConsAllocationPairReturned kind queued target profiles before).phase = before.phase ∧
    (fullImageConsAllocationPairReturned kind queued target profiles before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageConsAllocationPairReturned kind queued target profiles before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.locked = false ∧
    (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.pending.nmi = before.bus.machine.pending.nmi  := by
  cases kind <;> unfold fullImageConsAllocationPairReturned fullImageConsAllocationPairRetired fullImageConsAllocationPairWritten fullImageConsAllocationPairData fullImageNativeTwoConsumed <;>
    split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImageCons_allocation_pair_returned_decision (kind : FullImageConsAllocationPairKind) (queued : Bool) (target : Nat) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false) (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.arch.flags
      (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.pending (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.recognition
      (fullImageConsAllocationPairReturned kind queued target profiles before).inputs.intr = .executeNext := by
  cases kind <;> unfold fullImageConsAllocationPairReturned fullImageConsAllocationPairRetired fullImageConsAllocationPairWritten fullImageConsAllocationPairData fullImageNativeTwoConsumed <;> split
  all_goals cases sampling : profiles.trapSampling <;>
    simp [fullImageConsAllocationPairReturned,InputControl.afterInstruction,fullImageConsAllocationPairRetired,ExecutionPhases.retire,fullImageConsAllocationPairWritten,ExecutionPhases.refreshed,FullImageConsAllocationPairKind.world,OperandBus.refresh,OperandBus.ramPlatform,fullImageConsAllocationPairData,
      ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageNativeTwoConsumed,fullImageGcPairConsumed,fullImageFreshTwoConsumed,FullImageConsAllocationPairKind.instruction,
      Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.windowFor,Retirement.trapAt,
      FullImageConsAllocationPairKind.arch,fullImageConsStoreArch,fullImageConsStoreInstruction,nativeConsAllocationFirstStoreInstruction,nativeConsAllocationSecondStoreInstruction,
      SectorLisp.X86.RuntimeCore.execute,SectorLisp.X86.LogicCore.execute,SectorLisp.X86.FullCore.execute,
      SectorLisp.X86.execute,SectorLisp.X86.setIp,SectorLisp.X86.setReg,SectorLisp.X86.storeWord,SectorLisp.X86.setMemory,SectorLisp.X86.writeOperand,
      InterruptControl.chooseBoundary,sampling,noNmi,noIntr,noTrap]

theorem fullImageCons_allocation_pair_returned_noGrant (kind : FullImageConsAllocationPairKind) (queued : Bool) (target : Nat) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false) (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageConsAllocationPairReturned kind queued target profiles before).bus (fullImageConsAllocationPairReturned kind queued target profiles before).inputs.hold = none := by
  cases kind <;> unfold fullImageConsAllocationPairReturned fullImageConsAllocationPairRetired fullImageConsAllocationPairWritten fullImageConsAllocationPairData fullImageNativeTwoConsumed <;> split
  all_goals simpa [BusControl.grantDecision,fullImageConsAllocationPairReturned,InputControl.afterInstruction,fullImageConsAllocationPairRetired,
    ExecutionPhases.retire,fullImageConsAllocationPairWritten,ExecutionPhases.refreshed,FullImageConsAllocationPairKind.world,OperandBus.refresh,OperandBus.ramPlatform,fullImageConsAllocationPairData,ExecutionPhases.begin,ExecutionData.beginInstruction,fullImageGcPairConsumed,fullImageFreshTwoConsumed,
    FullImageConsAllocationPairKind.instruction,Retirement.finishData,Retirement.needsQueueReset,unlocked] using noGrant


def fullImageConsAllocationNextOpcode (kind : FullImageConsAllocationPairKind) : Byte := if kind = .second then 0xe9 else 0x89

/-- The actual third compiler byte is retained after odd pair consumption. -/
theorem fullCompile_cons_allocation_pair_returned_queue {text : String} {image : Image} {target : Nat}
    (kind : FullImageConsAllocationPairKind) (queued : Bool) (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment) (found : lookupLabel image.labels 6 = .ok target)
    (queuedOdd : queued = true → (target+24+kind.offset)%2 = 1) :
    (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.prefetch.bytes =
      (if target%2 = 0 then [] else [fullImageConsAllocationNextOpcode kind]) ∧
    (fullImageConsAllocationPairReturned kind queued target profiles before).bus.machine.prefetch.nextOffset =
      BitVec.ofNat 16 (target+24+kind.offset+(if target%2 = 0 then 2 else 3)) := by
  rw [(fullImageCons_allocation_pair_returned_frame kind queued target profiles before).1]
  obtain ⟨bound,loaded⟩ := fullCompile_cons_allocation_code compiled code found
  have fixed : before.bus.machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment];rfl
  have parity : (target+24+kind.offset)%2 = target%2 := by cases kind <;> simp [FullImageConsAllocationPairKind.offset,Nat.add_mod]
  have aligned : fullImageNativeTwoAligned before.bus.machine (BitVec.ofNat 16 (target+24+kind.offset)) = decide (target%2 = 0) := by
    change fullImageGcGuardCodeAligned before.bus.machine _ = _
    rw [fullImageCode_alignment before.bus.machine _ fixed (by cases kind <;> simp only [FullImageConsAllocationPairKind.offset] <;> omega),parity]
  have nextByte := loaded (kind.offset+2) (fullImageConsAllocationNextOpcode kind) (by
    cases kind <;> simp [FullImageConsAllocationPairKind.offset,fullImageConsAllocationNextOpcode,nativeConsAllocationBytes])
  have pair := fullImageCode_word_bytes before.bus.machine (target+24+kind.offset+1) fixed
    (by cases kind <;> simp only [FullImageConsAllocationPairKind.offset] <;> omega)
  have cur : (BitVec.ofNat 16 (target+24+kind.offset) : Word)+1 = BitVec.ofNat 16 (target+24+kind.offset+1) := BitVec.ofNat_add_ofNat _ _
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine ((BitVec.ofNat 16 (target+24+kind.offset) : Word)+1)) = fullImageConsAllocationNextOpcode kind := by
    rw [cur]
    exact pair.2.trans (by rw [cs];simpa only [show (Full.stackGuard.map Asm.size).sum = 12 by rfl,
      show target+12+12+(kind.offset+2) = target+24+kind.offset+1+1 by omega] using nextByte)
  by_cases even : target%2 = 0
  · have noQueue : queued = false := by
      cases q : queued
      · rfl
      · have odd := queuedOdd q;rw [parity,even] at odd;contradiction
    simp only [fullImageNativeTwoConsumed,noQueue,aligned,even,decide_true,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false]
    exact ⟨rfl,BitVec.ofNat_add_ofNat _ _⟩
  · simp only [fullImageNativeTwoConsumed,aligned,even,decide_false,Bool.not_false,Bool.or_true,ite_true]
    simp only [fullImageGcPairConsumed,high]
    exact ⟨rfl,by rw [BitVec.add_assoc];exact BitVec.ofNat_add_ofNat _ _⟩

end SlispCompiler.Correctness
