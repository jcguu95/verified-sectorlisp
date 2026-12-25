import SlispCompiler.Correctness.FullImageGcGuardFreshEntry
import SlispCompiler.Correctness.FullImageGcPrepArithmetic

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcGuardBoundaryAddress (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .ds) 0xfffc

def fullImageGcGuardBoundaryWord (st : ArchitecturalState) : Word :=
  SectorLisp.X86.read16 st.memory (fullImageGcGuardBoundaryAddress st)

def fullImageGcGuardCmpBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  [.readAlignedWord (.memory (fullImageGcGuardBoundaryAddress st)) (fullImageGcGuardBoundaryWord st)]

theorem fullImageGc_guard_boundary_aligned (st : ArchitecturalState) :
    (BusAccess.Target.memory (fullImageGcGuardBoundaryAddress st)).aligned = true := by
  simp [fullImageGcGuardBoundaryAddress,BusAccess.Target.aligned,SectorLisp.X86.physical,
    Nat.add_mod,Nat.mul_mod]

theorem fullImageGc_guard_cmp_flags (left right : Word) (old : Flags) :
    Arithmetic.aluFlags .word .cmp left right old false =
      SectorLisp.X86.aluFlags .cmp left right old := by
  change Arithmetic.aluFlags .word .sub left right old false =
    SectorLisp.X86.aluFlags .sub left right old
  exact fullImageGc_sub_word_flags left right old

def fullImageGcGuardCmpArch (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
    (Arithmetic.aluFlags .word .cmp (before.regs .sp) (fullImageGcGuardBoundaryWord before)
      before.flags false)) 4

theorem fullImageGc_guard_cmp_arch (before : ArchitecturalState) :
    fullImageGcGuardCmpArch before = SectorLisp.X86.RuntimeCore.execute false nativeConsCmpInstruction 4 before := by
  unfold fullImageGcGuardCmpArch
  rw [fullImageGc_guard_cmp_flags]
  rfl

/-- Read the actual DS:FFFC boundary word; CMP writes only flags. -/
theorem fullImageGc_guard_cmp_action (profiles : ExecutionData.Profiles)
    (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 4 fullImageGcGuardDecoded.instruction
      before before.memory (fullImageGcGuardCmpBeats before)
      (fullImageGcGuardCmpArch before) before.memory := by
  have address : OperandBus.freeze before none (.mem ⟨.direct,0xfffc,.word⟩ : Operand .word) =
      .memory (fullImageGcGuardBoundaryAddress before) := by
    simp [OperandBus.freeze,operandAddress,effectiveOffset,EA16.defaultSegment,
      fullImageGcGuardBoundaryAddress]
  apply ExecutionData.Action.arithmetic
  apply ArithmeticBus.Action.compare .word (.reg .sp) (.operand (.mem ⟨.direct,0xfffc,.word⟩))
    before before.memory before.memory before.memory (before.regs .sp)
    (fullImageGcGuardBoundaryWord before) [] (fullImageGcGuardCmpBeats before)
  · exact OperandBus.Read.wordRegister .sp before.memory
  · apply ArithmeticBus.ReadSource.operand
    rw [address]
    exact OperandBus.Read.wordMemory _ _ _ _ _
      (BusAccess.ReadWord.aligned _ _ _ _ (fullImageGc_guard_boundary_aligned before)
        (BusAccess.RamStep.readWord before.memory (fullImageGcGuardBoundaryAddress before)))

def fullImageGcGuardCmpData (cursor : Word) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageGcGuardConsumed before.bus.machine cursor }
    before.bus.machine.arch.memory []

def fullImageGcGuardCmpRetired (profiles : ExecutionData.Profiles) (cursor : Word)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageGcGuardDecoded.instruction before.bus.machine
    (fullImageGcGuardCmpData cursor before) (fullImageGcGuardCmpArch before.bus.machine.arch)

def fullImageGcGuardCmpReturned (profiles : ExecutionData.Profiles) (cursor : Word)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageGcGuardCmpRetired profiles cursor before) before.inputs

/-- Both instruction alignments share the same actual operand bus epoch and
CMP retirement. No successful parse or execution history is a premise. -/
theorem fullCompile_gc_guard_cmp_event_step {text : String} {image : Image} {target : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 target)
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
      (.ordinary (.instruction (fullImageGcGuardFetchEvents before.bus.machine (BitVec.ofNat 16 target))
        (fullImageGcReadEpochEvents (fullImageGcGuardCmpBeats before.bus.machine.arch))
        (fullImageGcGuardCmpBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) before)) := by
  let cursor := BitVec.ofNat 16 target
  let parsed := fullCompile_gc_guard_fresh_parsed compiled code cs found fresh next owner
  have dataArch : (fullImageGcGuardCmpData cursor before).bus.machine.arch = before.bus.machine.arch := by
    unfold fullImageGcGuardCmpData fullImageGcGuardConsumed
    split <;> rfl
  have dataOwner : (fullImageGcGuardCmpData cursor before).bus.machine.busOwner = .cpu := by
    unfold fullImageGcGuardCmpData fullImageGcGuardConsumed
    split <;> exact owner
  have dataGrant : BusControl.grantDecision (fullImageGcGuardCmpData cursor before).bus before.inputs.hold = none := by
    unfold fullImageGcGuardCmpData fullImageGcGuardConsumed
    split <;> simpa [ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageFreshFourEvenConsumed,fullImageFreshFourOddConsumed,BusControl.grantDecision] using noGrant
  have response : BusAccess.RamStep (fullImageGcGuardCmpData cursor before).world
      (.readAlignedWord (.memory (fullImageGcGuardBoundaryAddress before.bus.machine.arch))
        (fullImageGcGuardBoundaryWord before.bus.machine.arch))
      (fullImageGcGuardCmpData cursor before).world := BusAccess.RamStep.readWord _ _
  have history := fullImageGcReadBeat_epoch (before := fullImageGcGuardCmpData cursor before)
    (inputs := before.inputs) rfl noReset dataOwner idle dataGrant (by rw [dataArch]; rfl) response
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events (fullImageGcReadEpochEvents (fullImageGcGuardCmpBeats before.bus.machine.arch))
      (fullImageGcGuardCmpBeats before.bus.machine.arch)
      (fullImageGcGuardCmpRetired profiles cursor before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed idle
      noAcknowledge none _ (fullImageGcGuardCmpData cursor before) (fullImageGcGuardCmpArch before.bus.machine.arch)
      rfl history (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 4 fullImageGcGuardDecoded.instruction
          (fullImageGcGuardCmpData cursor before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImageGc_guard_cmp_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _
    (fullImageGcGuardCmpRetired profiles cursor before) before.inputs canOperate boundary running decision epoch)

theorem fullImageGc_guard_cmp_returned_frame (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory) :
    (fullImageGcGuardCmpReturned profiles cursor before).bus.machine.arch = fullImageGcGuardCmpArch before.bus.machine.arch ∧
    (fullImageGcGuardCmpReturned profiles cursor before).bus.machine.prefetch = (fullImageGcGuardConsumed before.bus.machine cursor).prefetch ∧
    (fullImageGcGuardCmpReturned profiles cursor before).bus.machine.arch.regs = before.bus.machine.arch.regs ∧
    (fullImageGcGuardCmpReturned profiles cursor before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageGcGuardCmpReturned profiles cursor before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageGcGuardCmpReturned profiles cursor before).bus.machine.arch.ip = before.bus.machine.arch.ip+4 ∧
    (fullImageGcGuardCmpReturned profiles cursor before).world = before.bus.machine.arch.memory ∧
    (fullImageGcGuardCmpReturned profiles cursor before).inputs = before.inputs := by
  unfold fullImageGcGuardCmpReturned fullImageGcGuardCmpRetired fullImageGcGuardCmpData fullImageGcGuardConsumed
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImageGc_guard_cmp_returned_control (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory) :
    (fullImageGcGuardCmpReturned profiles cursor before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageGcGuardCmpReturned profiles cursor before).bus.machine.mode = .running ∧
    (fullImageGcGuardCmpReturned profiles cursor before).previousReset = before.previousReset ∧
    (fullImageGcGuardCmpReturned profiles cursor before).phase = before.phase ∧
    (fullImageGcGuardCmpReturned profiles cursor before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageGcGuardCmpReturned profiles cursor before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageGcGuardCmpReturned profiles cursor before).bus.machine.locked = false ∧
    (fullImageGcGuardCmpReturned profiles cursor before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageGcGuardCmpReturned profiles cursor before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  unfold fullImageGcGuardCmpReturned fullImageGcGuardCmpRetired fullImageGcGuardCmpData fullImageGcGuardConsumed
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullCompile_gc_guard_cmp_returned_core {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 target) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) before).bus.machine.arch := by
  rw [(fullImageGc_guard_cmp_returned_frame profiles (BitVec.ofNat 16 target) before).1,
    fullImageGc_guard_cmp_arch]
  obtain ⟨selected,selectedFound,baseBound,bytes⟩ := fullCompile_nativeGcStackGuardCode compiled
  have same : selected = target := by rw [found] at selectedFound; exact Except.ok.inj selectedFound.symm
  subst selected
  have four := congrArg (List.take 4) bytes
  simp only [List.take_take] at four
  exact nativeCons_label6_cmp_step (nativeGcGuardLoaded_of_code baseBound four code) cs entry

/-- Recover the boundary from the actual compiler data-byte view. -/
theorem fullCompile_gc_guard_boundary_word {text : String} {image : Image} {st : ArchitecturalState}
    (compiled : Full.compile text = .ok image) (data : DataBytesLoaded image st)
    (ds : st.segments .ds = BitVec.ofNat 16 image.layout.segment) :
    fullImageGcGuardBoundaryWord st = BitVec.ofNat 16 16416 := by
  have members := fullCompile_stackBoundary_bytes compiled
  have low := data 65532 (BitVec.ofNat 8 0x20) members.1
  have high := data 65533 (BitVec.ofNat 8 0x40) members.2
  have segment := (fullCompile_loaderCertificate compiled).addresses.dataSegment
  have nextAddress : SectorLisp.X86.physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65532)+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 0x7c0) (BitVec.ofNat 16 65533) := by decide
  rw [segment] at low high
  unfold fullImageGcGuardBoundaryWord fullImageGcGuardBoundaryAddress
  change SectorLisp.X86.read16 st.memory
    (SectorLisp.X86.physical (st.segments .ds) (BitVec.ofNat 16 65532)) = _
  rw [ds,segment]
  simp only [SectorLisp.X86.read16]
  rw [nextAddress,low,high]
  rfl

theorem fullCompile_gc_guard_cmp_returned_carry {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (cursor : Word) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (data : DataBytesLoaded image before.bus.machine.arch)
    (ds : before.bus.machine.arch.segments .ds = BitVec.ofNat 16 image.layout.segment)
    (floor : 16416 ≤ (before.bus.machine.arch.regs .sp).toNat) :
    (fullImageGcGuardCmpReturned profiles cursor before).bus.machine.arch.flags.carry = false := by
  rw [(fullImageGc_guard_cmp_returned_frame profiles cursor before).1,fullImageGc_guard_cmp_arch]
  change decide ((before.bus.machine.arch.regs .sp).toNat <
    (fullImageGcGuardBoundaryWord before.bus.machine.arch).toNat) = false
  rw [fullCompile_gc_guard_boundary_word compiled data ds]
  simp [show ¬ (before.bus.machine.arch.regs .sp).toNat < 16416 by omega]

theorem fullImageGc_guard_cmp_returned_stack_word (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory) (offset : Word) :
    SectorLisp.X86.loadWord (fullImageGcGuardCmpReturned profiles cursor before).bus.machine.arch .ss offset =
      SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
  obtain ⟨_,_,_,segments,memory,_⟩ := fullImageGc_guard_cmp_returned_frame profiles cursor before
  simp only [SectorLisp.X86.loadWord,segments,memory]


theorem fullImageGc_guard_cmp_returned_decision (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageGcGuardCmpReturned profiles cursor before).bus.machine.arch.flags
      (fullImageGcGuardCmpReturned profiles cursor before).bus.machine.pending
      (fullImageGcGuardCmpReturned profiles cursor before).bus.machine.recognition
      (fullImageGcGuardCmpReturned profiles cursor before).inputs.intr = .executeNext := by
  unfold fullImageGcGuardCmpReturned fullImageGcGuardCmpRetired fullImageGcGuardCmpData fullImageGcGuardConsumed
  split
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshFourEvenConsumed,fullImageFreshFourOddConsumed,fullImageGcGuardDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageGcGuardCmpArch,ExecutionData.advance,
        ArithmeticBus.flagged,OperandBus.refresh,Arithmetic.aluFlags,Arithmetic.carryFlags,
        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImageGc_guard_cmp_returned_noGrant (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageGcGuardCmpReturned profiles cursor before).bus
      (fullImageGcGuardCmpReturned profiles cursor before).inputs.hold = none := by
  unfold fullImageGcGuardCmpReturned fullImageGcGuardCmpRetired fullImageGcGuardCmpData fullImageGcGuardConsumed
  split <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageGcGuardDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshFourEvenConsumed,fullImageFreshFourOddConsumed,unlocked] using noGrant

/-- The odd-entry queue contains the actual fifth compiler byte,72. An even
entry consumes the entire queue. Neither branch assumes a queued opcode. -/
theorem fullCompile_gc_guard_cmp_returned_queue {text : String} {image : Image} {target : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 7 = .ok target) :
    (fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) before).bus.machine.prefetch.bytes =
      (if fullImageGcGuardCodeAligned before.bus.machine (BitVec.ofNat 16 target) then [] else [0x72]) ∧
    (fullImageGcGuardCmpReturned profiles (BitVec.ofNat 16 target) before).bus.machine.prefetch.nextOffset =
      BitVec.ofNat 16 (target+(if fullImageGcGuardCodeAligned before.bus.machine (BitVec.ofNat 16 target) then 4 else 5)) := by
  have frame := (fullImageGc_guard_cmp_returned_frame profiles (BitVec.ofNat 16 target) before).2.1
  rw [frame]
  obtain ⟨bound,loaded⟩ := fullCompile_gc_guard_code compiled code cs found
  have fixed : before.bus.machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have pair := fullImageCode_word_bytes before.bus.machine (target+3) fixed (by omega)
  have byte := loaded 4 (0x72 : Byte) (by decide)
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine
      ((BitVec.ofNat 16 target : Word)+1+2)) = 0x72 := by
    have cur : (BitVec.ofNat 16 target : Word)+1+2 = BitVec.ofNat 16 (target+3) := by
      rw [BitVec.add_assoc]
      exact BitVec.ofNat_add_ofNat target 3
    rw [cur]
    exact pair.2.trans (by simpa only [Nat.add_assoc,show 3+1=4 by rfl] using byte)
  unfold fullImageGcGuardConsumed
  split
  · exact ⟨rfl,by
      change (BitVec.ofNat 16 target : Word)+2+2 = BitVec.ofNat 16 (target+4)
      rw [BitVec.add_assoc]
      exact BitVec.ofNat_add_ofNat target 4⟩
  · exact ⟨by simpa only [fullImageFreshFourOddConsumed,high],by
      change (BitVec.ofNat 16 target : Word)+1+2+2 = BitVec.ofNat 16 (target+5)
      rw [BitVec.add_assoc,BitVec.add_assoc]
      exact BitVec.ofNat_add_ofNat target 5⟩

theorem fullImageGc_guard_cmp_returned_return_word (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory) :
    SectorLisp.X86.loadWord (fullImageGcGuardCmpReturned profiles cursor before).bus.machine.arch .ss
      ((fullImageGcGuardCmpReturned profiles cursor before).bus.machine.arch.regs .sp) =
        SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
  obtain ⟨_,_,regs,segments,memory,_⟩ := fullImageGc_guard_cmp_returned_frame profiles cursor before
  simp only [SectorLisp.X86.loadWord,regs,segments,memory]

end SlispCompiler.Correctness

