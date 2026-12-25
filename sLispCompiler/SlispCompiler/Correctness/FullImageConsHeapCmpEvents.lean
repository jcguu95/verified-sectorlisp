import SlispCompiler.Correctness.FullImageConsHeapFreshEntry
import SlispCompiler.Correctness.FullImageGcPrepArithmetic

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageConsHeapBoundaryAddress (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .ds) 0xfffe

def fullImageConsHeapBoundaryWord (st : ArchitecturalState) : Word :=
  SectorLisp.X86.read16 st.memory (fullImageConsHeapBoundaryAddress st)

def fullImageConsHeapCmpBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  [.readAlignedWord (.memory (fullImageConsHeapBoundaryAddress st)) (fullImageConsHeapBoundaryWord st)]

theorem fullImageCons_heap_boundary_aligned (st : ArchitecturalState) :
    (BusAccess.Target.memory (fullImageConsHeapBoundaryAddress st)).aligned = true := by
  simp [fullImageConsHeapBoundaryAddress,BusAccess.Target.aligned,SectorLisp.X86.physical,
    Nat.add_mod,Nat.mul_mod]

theorem fullImageCons_heap_cmp_flags (left right : Word) (old : Flags) :
    Arithmetic.aluFlags .word .cmp left right old false =
      SectorLisp.X86.aluFlags .cmp left right old := by
  change Arithmetic.aluFlags .word .sub left right old false =
    SectorLisp.X86.aluFlags .sub left right old
  exact fullImageGc_sub_word_flags left right old

def fullImageConsHeapCmpArch (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
    (Arithmetic.aluFlags .word .cmp (before.regs .cx) (fullImageConsHeapBoundaryWord before)
      before.flags false)) 4

theorem fullImageCons_heap_cmp_arch (before : ArchitecturalState) :
    fullImageConsHeapCmpArch before = SectorLisp.X86.RuntimeCore.execute false nativeConsHeapCmpInstruction 4 before := by
  unfold fullImageConsHeapCmpArch
  rw [fullImageCons_heap_cmp_flags]
  rfl

/-- Read the actual DS:FFFE boundary word; CMP writes only flags. -/
theorem fullImageCons_heap_cmp_action (profiles : ExecutionData.Profiles)
    (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 4 fullImageConsHeapCmpDecoded.instruction
      before before.memory (fullImageConsHeapCmpBeats before)
      (fullImageConsHeapCmpArch before) before.memory := by
  have address : OperandBus.freeze before none (.mem ⟨.direct,0xfffe,.word⟩ : Operand .word) =
      .memory (fullImageConsHeapBoundaryAddress before) := by
    simp [OperandBus.freeze,operandAddress,effectiveOffset,EA16.defaultSegment,
      fullImageConsHeapBoundaryAddress]
  apply ExecutionData.Action.arithmetic
  apply ArithmeticBus.Action.compare .word (.reg .cx) (.operand (.mem ⟨.direct,0xfffe,.word⟩))
    before before.memory before.memory before.memory (before.regs .cx)
    (fullImageConsHeapBoundaryWord before) [] (fullImageConsHeapCmpBeats before)
  · exact OperandBus.Read.wordRegister .cx before.memory
  · apply ArithmeticBus.ReadSource.operand
    rw [address]
    exact OperandBus.Read.wordMemory _ _ _ _ _
      (BusAccess.ReadWord.aligned _ _ _ _ (fullImageCons_heap_boundary_aligned before)
        (BusAccess.RamStep.readWord before.memory (fullImageConsHeapBoundaryAddress before)))

def fullImageConsHeapCmpData (cursor : Word) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageGcGuardConsumed before.bus.machine cursor }
    before.bus.machine.arch.memory []

def fullImageConsHeapCmpRetired (profiles : ExecutionData.Profiles) (cursor : Word)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageConsHeapCmpDecoded.instruction before.bus.machine
    (fullImageConsHeapCmpData cursor before) (fullImageConsHeapCmpArch before.bus.machine.arch)

def fullImageConsHeapCmpReturned (profiles : ExecutionData.Profiles) (cursor : Word)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageConsHeapCmpRetired profiles cursor before) before.inputs

/-- Both instruction alignments share the same actual operand bus epoch and
CMP retirement. No successful parse or execution history is a premise. -/
theorem fullCompile_cons_heap_cmp_event_step {text : String} {image : Image} {target start : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target) (location : start = target+12)
    (fresh : before.bus.machine.prefetch.bytes = []) (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 start)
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
      (.ordinary (.instruction (fullImageGcGuardFetchEvents before.bus.machine (BitVec.ofNat 16 start))
        (fullImageGcReadEpochEvents (fullImageConsHeapCmpBeats before.bus.machine.arch))
        (fullImageConsHeapCmpBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageConsHeapCmpReturned profiles (BitVec.ofNat 16 start) before)) := by
  let cursor := BitVec.ofNat 16 start
  let parsed := fullCompile_cons_heap_fresh_parsed compiled code cs found location fresh next owner
  have dataArch : (fullImageConsHeapCmpData cursor before).bus.machine.arch = before.bus.machine.arch := by
    unfold fullImageConsHeapCmpData fullImageGcGuardConsumed
    split <;> rfl
  have dataOwner : (fullImageConsHeapCmpData cursor before).bus.machine.busOwner = .cpu := by
    unfold fullImageConsHeapCmpData fullImageGcGuardConsumed
    split <;> exact owner
  have dataGrant : BusControl.grantDecision (fullImageConsHeapCmpData cursor before).bus before.inputs.hold = none := by
    unfold fullImageConsHeapCmpData fullImageGcGuardConsumed
    split <;> simpa [ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageFreshFourEvenConsumed,fullImageFreshFourOddConsumed,BusControl.grantDecision] using noGrant
  have response : BusAccess.RamStep (fullImageConsHeapCmpData cursor before).world
      (.readAlignedWord (.memory (fullImageConsHeapBoundaryAddress before.bus.machine.arch))
        (fullImageConsHeapBoundaryWord before.bus.machine.arch))
      (fullImageConsHeapCmpData cursor before).world := BusAccess.RamStep.readWord _ _
  have history := fullImageGcReadBeat_epoch (before := fullImageConsHeapCmpData cursor before)
    (inputs := before.inputs) rfl noReset dataOwner idle dataGrant (by rw [dataArch]; rfl) response
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events (fullImageGcReadEpochEvents (fullImageConsHeapCmpBeats before.bus.machine.arch))
      (fullImageConsHeapCmpBeats before.bus.machine.arch)
      (fullImageConsHeapCmpRetired profiles cursor before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed idle
      noAcknowledge none _ (fullImageConsHeapCmpData cursor before) (fullImageConsHeapCmpArch before.bus.machine.arch)
      rfl history (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 4 fullImageConsHeapCmpDecoded.instruction
          (fullImageConsHeapCmpData cursor before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImageCons_heap_cmp_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _
    (fullImageConsHeapCmpRetired profiles cursor before) before.inputs canOperate boundary running decision epoch)

theorem fullImageCons_heap_cmp_returned_frame (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory) :
    (fullImageConsHeapCmpReturned profiles cursor before).bus.machine.arch = fullImageConsHeapCmpArch before.bus.machine.arch ∧
    (fullImageConsHeapCmpReturned profiles cursor before).bus.machine.prefetch = (fullImageGcGuardConsumed before.bus.machine cursor).prefetch ∧
    (fullImageConsHeapCmpReturned profiles cursor before).bus.machine.arch.regs = before.bus.machine.arch.regs ∧
    (fullImageConsHeapCmpReturned profiles cursor before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageConsHeapCmpReturned profiles cursor before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageConsHeapCmpReturned profiles cursor before).bus.machine.arch.ip = before.bus.machine.arch.ip+4 ∧
    (fullImageConsHeapCmpReturned profiles cursor before).world = before.bus.machine.arch.memory ∧
    (fullImageConsHeapCmpReturned profiles cursor before).inputs = before.inputs := by
  unfold fullImageConsHeapCmpReturned fullImageConsHeapCmpRetired fullImageConsHeapCmpData fullImageGcGuardConsumed
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImageCons_heap_cmp_returned_control (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory) :
    (fullImageConsHeapCmpReturned profiles cursor before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageConsHeapCmpReturned profiles cursor before).bus.machine.mode = .running ∧
    (fullImageConsHeapCmpReturned profiles cursor before).previousReset = before.previousReset ∧
    (fullImageConsHeapCmpReturned profiles cursor before).phase = before.phase ∧
    (fullImageConsHeapCmpReturned profiles cursor before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageConsHeapCmpReturned profiles cursor before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageConsHeapCmpReturned profiles cursor before).bus.machine.locked = false ∧
    (fullImageConsHeapCmpReturned profiles cursor before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageConsHeapCmpReturned profiles cursor before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  unfold fullImageConsHeapCmpReturned fullImageConsHeapCmpRetired fullImageConsHeapCmpData fullImageGcGuardConsumed
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullCompile_cons_heap_cmp_returned_core {text : String} {image : Image} {target start : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target) (location : start = target+12)
    (entry : before.bus.machine.arch.ip = BitVec.ofNat 16 start) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageConsHeapCmpReturned profiles (BitVec.ofNat 16 start) before).bus.machine.arch := by
  rw [(fullImageCons_heap_cmp_returned_frame profiles (BitVec.ofNat 16 start) before).1,
    fullImageCons_heap_cmp_arch]
  obtain ⟨chosen,chosenFound,baseBound,bytes⟩ := fullCompile_nativeConsHeapCmpCode compiled
  have same : chosen = target := by rw [found] at chosenFound;exact Except.ok.inj chosenFound.symm
  subst chosen
  exact nativeCons_label6_heapCmp_step (nativeConsHeapCmpLoaded_of_code baseBound bytes code) cs (by
    change before.bus.machine.arch.ip = BitVec.ofNat 16 (target+12)
    simpa only [location] using entry)

theorem fullImageCons_heap_cmp_returned_stack_word (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory) (offset : Word) :
    SectorLisp.X86.loadWord (fullImageConsHeapCmpReturned profiles cursor before).bus.machine.arch .ss offset =
      SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
  obtain ⟨_,_,_,segments,memory,_⟩ := fullImageCons_heap_cmp_returned_frame profiles cursor before
  simp only [SectorLisp.X86.loadWord,segments,memory]


theorem fullImageCons_heap_cmp_returned_decision (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageConsHeapCmpReturned profiles cursor before).bus.machine.arch.flags
      (fullImageConsHeapCmpReturned profiles cursor before).bus.machine.pending
      (fullImageConsHeapCmpReturned profiles cursor before).bus.machine.recognition
      (fullImageConsHeapCmpReturned profiles cursor before).inputs.intr = .executeNext := by
  unfold fullImageConsHeapCmpReturned fullImageConsHeapCmpRetired fullImageConsHeapCmpData fullImageGcGuardConsumed
  split
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshFourEvenConsumed,fullImageFreshFourOddConsumed,fullImageConsHeapCmpDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageConsHeapCmpArch,ExecutionData.advance,
        ArithmeticBus.flagged,OperandBus.refresh,Arithmetic.aluFlags,Arithmetic.carryFlags,
        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImageCons_heap_cmp_returned_noGrant (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageConsHeapCmpReturned profiles cursor before).bus
      (fullImageConsHeapCmpReturned profiles cursor before).inputs.hold = none := by
  unfold fullImageConsHeapCmpReturned fullImageConsHeapCmpRetired fullImageConsHeapCmpData fullImageGcGuardConsumed
  split <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageConsHeapCmpDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshFourEvenConsumed,fullImageFreshFourOddConsumed,unlocked] using noGrant

/-- The odd-entry queue contains the actual fifth compiler byte,72. An even
entry consumes the entire queue. Neither branch assumes a queued opcode. -/
theorem fullCompile_cons_heap_cmp_returned_queue {text : String} {image : Image} {target start : Nat}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 6 = .ok target) (location : start = target+12) :
    (fullImageConsHeapCmpReturned profiles (BitVec.ofNat 16 start) before).bus.machine.prefetch.bytes =
      (if fullImageGcGuardCodeAligned before.bus.machine (BitVec.ofNat 16 start) then [] else [0x77]) ∧
    (fullImageConsHeapCmpReturned profiles (BitVec.ofNat 16 start) before).bus.machine.prefetch.nextOffset =
      BitVec.ofNat 16 (start+(if fullImageGcGuardCodeAligned before.bus.machine (BitVec.ofNat 16 start) then 4 else 5)) := by
  have frame := (fullImageCons_heap_cmp_returned_frame profiles (BitVec.ofNat 16 start) before).2.1
  rw [frame]
  obtain ⟨bound,loaded⟩ := fullCompile_cons_heap_code compiled code cs found location
  have fixed : before.bus.machine.arch.segments .cs = 0x2000 := by
    rw [cs,(fullCompile_loaderCertificate compiled).addresses.executionSegment]; rfl
  have pair := fullImageCode_word_bytes before.bus.machine (start+3) fixed (by omega)
  have byte := loaded 4 (0x77 : Byte) (by decide)
  have high : BusAccess.highByte (fullImageFreshTripleWord before.bus.machine
      ((BitVec.ofNat 16 start : Word)+1+2)) = 0x77 := by
    have cur : (BitVec.ofNat 16 start : Word)+1+2 = BitVec.ofNat 16 (start+3) := by
      rw [BitVec.add_assoc]
      exact BitVec.ofNat_add_ofNat start 3
    rw [cur]
    exact pair.2.trans (by simpa only [Nat.add_assoc,show 3+1=4 by rfl] using byte)
  unfold fullImageGcGuardConsumed
  split
  · exact ⟨rfl,by
      change (BitVec.ofNat 16 start : Word)+2+2 = BitVec.ofNat 16 (start+4)
      rw [BitVec.add_assoc]
      exact BitVec.ofNat_add_ofNat start 4⟩
  · exact ⟨by simpa only [fullImageFreshFourOddConsumed,high],by
      change (BitVec.ofNat 16 start : Word)+1+2+2 = BitVec.ofNat 16 (start+5)
      rw [BitVec.add_assoc,BitVec.add_assoc]
      exact BitVec.ofNat_add_ofNat start 5⟩

theorem fullImageCons_heap_cmp_returned_return_word (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory) :
    SectorLisp.X86.loadWord (fullImageConsHeapCmpReturned profiles cursor before).bus.machine.arch .ss
      ((fullImageConsHeapCmpReturned profiles cursor before).bus.machine.arch.regs .sp) =
        SectorLisp.X86.loadWord before.bus.machine.arch .ss (before.bus.machine.arch.regs .sp) := by
  obtain ⟨_,_,regs,segments,memory,_⟩ := fullImageCons_heap_cmp_returned_frame profiles cursor before
  simp only [SectorLisp.X86.loadWord,regs,segments,memory]

end SlispCompiler.Correctness
