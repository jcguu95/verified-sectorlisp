import SlispCompiler.Correctness.FullImageGcGuardCmpEvents
import SlispCompiler.Correctness.FullImageNativeEventReady
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- Real native CMP DI,DS:FFFE with both RAM-fetch alignments and aligned
operand bus epoch; no successful branch or scanner history is assumed.
Aided by Muse Spark and Codex. -/
def fullImageRead20BufferCmpDecoded : Decoded := {
  rawPrefixes:=[],prefixAssessment:=assessPrefixes []
  instruction:=.alu .cmp .word (.reg .di) (.operand (.mem ⟨.direct,0xfffe,.word⟩))
  formValid:=by decide,length:=4,remaining:=[] }
def fullImageRead20BufferCmpInstruction : SectorLisp.X86.RuntimeCore.Instruction :=
  .base (.base (.core (.alu .cmp (.reg .di) (.memory ⟨none,none,0xfffe,.ds⟩))))
theorem fullImage_read20_buffer_cmp_decode : decode [0x3b,0x3e,0xfe,0xff]=.ok fullImageRead20BufferCmpDecoded := rfl
theorem fullImage_read20_buffer_cmp_fresh_read {machine : Machine} {target : Nat}
    (fixed : machine.arch.segments .cs=0x2000) (bound : target+6≤65536)
    (loaded : ∀ i byte, ([0x3b,0x3e,0xfe,0xff,0x77,3].map (BitVec.ofNat 8))[i]?=some byte →
      machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (target+i)))=byte)
    (fresh : machine.prefetch.bytes = []) (next : machine.prefetch.nextOffset = BitVec.ofNat 16 target)
    (owner : machine.busOwner = .cpu) :
    PrefetchBus.ReadBytes OperandBus.ramPlatform true machine machine.arch.memory
      (fullImageGcGuardFetchEvents machine (BitVec.ofNat 16 target)) [0x3b,0x3e,0xfe,0xff]
      (fullImageGcGuardConsumed machine (BitVec.ofNat 16 target)) machine.arch.memory := by
  have byte (i : Nat) (inside : i < 6) :
      machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs)
        (BitVec.ofNat 16 (target+i))) =
        ([0x3b,0x3e,0xfe,0xff,0x77,0x03].map (BitVec.ofNat 8))[i] :=
    loaded i _ (List.getElem?_eq_getElem inside)
  have pair0 := fullImageCode_word_bytes machine target fixed (by omega)
  have pair1 := fullImageCode_word_bytes machine (target+1) fixed (by omega)
  have pair2 := fullImageCode_word_bytes machine (target+2) fixed (by omega)
  have pair3 := fullImageCode_word_bytes machine (target+3) fixed (by omega)
  have low0 : BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 target)) = 0x3b := by
    simpa [Nat.add_zero] using pair0.1.trans (byte 0 (by decide))
  have high0 : BusAccess.highByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 target)) = 0x3e :=
    pair0.2.trans (byte 1 (by decide))
  have low1 : BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+1))) = 0x3e :=
    pair1.1.trans (byte 1 (by decide))
  have high1 : BusAccess.highByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+1))) = 0xfe := by
    simpa [Nat.add_assoc] using pair1.2.trans (byte 2 (by decide))
  have low2 : BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+2))) = 0xfe :=
    pair2.1.trans (byte 2 (by decide))
  have high2 : BusAccess.highByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+2))) = 0xff := by
    simpa [Nat.add_assoc] using pair2.2.trans (byte 3 (by decide))
  have low3 : BusAccess.lowByte (fullImageFreshTripleWord machine (BitVec.ofNat 16 (target+3))) = 0xff :=
    pair3.1.trans (byte 3 (by decide))
  have cur1 : (BitVec.ofNat 16 target : Word)+1 = BitVec.ofNat 16 (target+1) := BitVec.ofNat_add_ofNat target 1
  have cur2 : (BitVec.ofNat 16 target : Word)+2 = BitVec.ofNat 16 (target+2) := BitVec.ofNat_add_ofNat target 2
  have cur3 : (BitVec.ofNat 16 target : Word)+1+2 = BitVec.ofNat 16 (target+3) := by
    rw [cur1]
    exact (BitVec.ofNat_add_ofNat (target+1) 2).trans (congrArg (BitVec.ofNat 16) (by omega))
  have cur12 : (BitVec.ofNat 16 (target+1) : Word)+2 = BitVec.ofNat 16 (target+3) :=
    (BitVec.ofNat_add_ofNat (target+1) 2).trans (congrArg (BitVec.ofNat 16) (by omega))
  by_cases aligned : fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 target) = true
  · simp only [fullImageGcGuardFetchEvents,fullImageGcGuardConsumed,aligned,ite_true]
    have even : target % 2 = 0 := by
      rw [fullImageCode_alignment machine target fixed (by omega)] at aligned
      exact of_decide_eq_true aligned
    have aligned2 : fullImageGcGuardCodeAligned machine ((BitVec.ofNat 16 target : Word)+2) = true := by
      rw [cur2,fullImageCode_alignment machine (target+2) fixed (by omega)]
      simp [even]
    have read := fullImage_fresh_four_even_read machine (BitVec.ofNat 16 target) fresh next owner aligned aligned2
    simpa only [cur2,low0,high0,low2,high2] using read
  · have odd : fullImageGcGuardCodeAligned machine (BitVec.ofNat 16 target) = false := Bool.eq_false_iff.mpr aligned
    simp only [fullImageGcGuardFetchEvents,fullImageGcGuardConsumed,odd,Bool.false_eq_true,ite_false]
    have parity : target % 2 = 1 := by
      rw [fullImageCode_alignment machine target fixed (by omega)] at odd
      have n := of_decide_eq_false odd
      omega
    have aligned1 : fullImageGcGuardCodeAligned machine ((BitVec.ofNat 16 target : Word)+1) = true := by
      rw [cur1,fullImageCode_alignment machine (target+1) fixed (by omega)]
      simp [Nat.add_mod,parity]
    have aligned3 : fullImageGcGuardCodeAligned machine ((BitVec.ofNat 16 target : Word)+1+2) = true := by
      rw [cur3,fullImageCode_alignment machine (target+3) fixed (by omega)]
      simp [Nat.add_mod,parity]
    have first : fullImageFreshFourOddByte machine (BitVec.ofNat 16 target) = 0x3b := by
      simpa [fullImageFreshFourOddByte] using byte 0 (by decide)
    have read := fullImage_fresh_four_odd_read machine (BitVec.ofNat 16 target) fresh next owner odd aligned1 aligned3
    simpa only [cur3,cur1,cur12,first,low1,high1,low3] using read

def fullImageRead20BufferCmpParsed {machine : Machine} {target : Nat}
    (fixed : machine.arch.segments .cs=0x2000) (bound : target+6≤65536)
    (loaded : ∀ i byte, ([0x3b,0x3e,0xfe,0xff,0x77,3].map (BitVec.ofNat 8))[i]?=some byte →
      machine.arch.memory (SectorLisp.X86.physical (machine.arch.segments .cs) (BitVec.ofNat 16 (target+i)))=byte)
    (fresh : machine.prefetch.bytes=[]) (next : machine.prefetch.nextOffset=BitVec.ofNat 16 target)
    (owner : machine.busOwner=.cpu) : ExecutionData.Parsed OperandBus.ramPlatform machine
      (fullImageGcGuardConsumed machine (BitVec.ofNat 16 target)) machine.arch.memory machine.arch.memory := {
  events:=fullImageGcGuardFetchEvents machine (BitVec.ofNat 16 target)
  bytes:=[0x3b,0x3e,0xfe,0xff],decoded:=fullImageRead20BufferCmpDecoded
  actualParse:=fullImage_read20_buffer_cmp_decode,exhausted:=rfl
  read:=fullImage_read20_buffer_cmp_fresh_read fixed bound loaded fresh next owner }

def fullImageRead20BufferBoundaryAddress (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .ds) 0xfffe

def fullImageRead20BufferBoundaryWord (st : ArchitecturalState) : Word :=
  SectorLisp.X86.read16 st.memory (fullImageRead20BufferBoundaryAddress st)

def fullImageRead20BufferCmpBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  [.readAlignedWord (.memory (fullImageRead20BufferBoundaryAddress st)) (fullImageRead20BufferBoundaryWord st)]

theorem fullImage_read20_buffer_boundary_aligned (st : ArchitecturalState) :
    (BusAccess.Target.memory (fullImageRead20BufferBoundaryAddress st)).aligned = true := by
  simp [fullImageRead20BufferBoundaryAddress,BusAccess.Target.aligned,SectorLisp.X86.physical,
    Nat.add_mod,Nat.mul_mod]

theorem fullImage_read20_buffer_cmp_flags (left right : Word) (old : Flags) :
    Arithmetic.aluFlags .word .cmp left right old false =
      SectorLisp.X86.aluFlags .cmp left right old := by
  change Arithmetic.aluFlags .word .sub left right old false =
    SectorLisp.X86.aluFlags .sub left right old
  exact fullImageGc_sub_word_flags left right old

def fullImageRead20BufferCmpArch (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
    (Arithmetic.aluFlags .word .cmp (before.regs .di) (fullImageRead20BufferBoundaryWord before)
      before.flags false)) 4

theorem fullImage_read20_buffer_cmp_arch (before : ArchitecturalState) :
    fullImageRead20BufferCmpArch before = SectorLisp.X86.RuntimeCore.execute false fullImageRead20BufferCmpInstruction 4 before := by
  unfold fullImageRead20BufferCmpArch
  rw [fullImage_read20_buffer_cmp_flags]
  rfl

/-- Read the actual DS:FFFC boundary word; CMP writes only flags. -/
theorem fullImage_read20_buffer_cmp_action (profiles : ExecutionData.Profiles)
    (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 4 fullImageRead20BufferCmpDecoded.instruction
      before before.memory (fullImageRead20BufferCmpBeats before)
      (fullImageRead20BufferCmpArch before) before.memory := by
  have address : OperandBus.freeze before none (.mem ⟨.direct,0xfffe,.word⟩ : Operand .word) =
      .memory (fullImageRead20BufferBoundaryAddress before) := by
    simp [OperandBus.freeze,operandAddress,effectiveOffset,EA16.defaultSegment,
      fullImageRead20BufferBoundaryAddress]
  apply ExecutionData.Action.arithmetic
  apply ArithmeticBus.Action.compare .word (.reg .di) (.operand (.mem ⟨.direct,0xfffe,.word⟩))
    before before.memory before.memory before.memory (before.regs .di)
    (fullImageRead20BufferBoundaryWord before) [] (fullImageRead20BufferCmpBeats before)
  · exact OperandBus.Read.wordRegister .di before.memory
  · apply ArithmeticBus.ReadSource.operand
    rw [address]
    exact OperandBus.Read.wordMemory _ _ _ _ _
      (BusAccess.ReadWord.aligned _ _ _ _ (fullImage_read20_buffer_boundary_aligned before)
        (BusAccess.RamStep.readWord before.memory (fullImageRead20BufferBoundaryAddress before)))

def fullImageRead20BufferCmpData (cursor : Word) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageGcGuardConsumed before.bus.machine cursor }
    before.bus.machine.arch.memory []

def fullImageRead20BufferCmpRetired (profiles : ExecutionData.Profiles) (cursor : Word)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageRead20BufferCmpDecoded.instruction before.bus.machine
    (fullImageRead20BufferCmpData cursor before) (fullImageRead20BufferCmpArch before.bus.machine.arch)

def fullImageRead20BufferCmpReturned (profiles : ExecutionData.Profiles) (cursor : Word)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageRead20BufferCmpRetired profiles cursor before) before.inputs


theorem fullImage_read20_buffer_cmp_event_step {target : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (fixed : before.bus.machine.arch.segments .cs=0x2000) (bound : target+6≤65536)
    (loaded : ∀ i byte, ([0x3b,0x3e,0xfe,0xff,0x77,3].map (BitVec.ofNat 8))[i]?=some byte →
      before.bus.machine.arch.memory (SectorLisp.X86.physical (before.bus.machine.arch.segments .cs) (BitVec.ofNat 16 (target+i)))=byte)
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
        (fullImageGcReadEpochEvents (fullImageRead20BufferCmpBeats before.bus.machine.arch))
        (fullImageRead20BufferCmpBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageRead20BufferCmpReturned profiles (BitVec.ofNat 16 target) before)) := by
  let cursor := BitVec.ofNat 16 target
  let parsed := fullImageRead20BufferCmpParsed fixed bound loaded fresh next owner
  have dataArch : (fullImageRead20BufferCmpData cursor before).bus.machine.arch = before.bus.machine.arch := by
    unfold fullImageRead20BufferCmpData fullImageGcGuardConsumed
    split <;> rfl
  have dataOwner : (fullImageRead20BufferCmpData cursor before).bus.machine.busOwner = .cpu := by
    unfold fullImageRead20BufferCmpData fullImageGcGuardConsumed
    split <;> exact owner
  have dataGrant : BusControl.grantDecision (fullImageRead20BufferCmpData cursor before).bus before.inputs.hold = none := by
    unfold fullImageRead20BufferCmpData fullImageGcGuardConsumed
    split <;> simpa [ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageFreshFourEvenConsumed,fullImageFreshFourOddConsumed,BusControl.grantDecision] using noGrant
  have response : BusAccess.RamStep (fullImageRead20BufferCmpData cursor before).world
      (.readAlignedWord (.memory (fullImageRead20BufferBoundaryAddress before.bus.machine.arch))
        (fullImageRead20BufferBoundaryWord before.bus.machine.arch))
      (fullImageRead20BufferCmpData cursor before).world := BusAccess.RamStep.readWord _ _
  have history := fullImageGcReadBeat_epoch (before := fullImageRead20BufferCmpData cursor before)
    (inputs := before.inputs) rfl noReset dataOwner idle dataGrant (by rw [dataArch]; rfl) response
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events (fullImageGcReadEpochEvents (fullImageRead20BufferCmpBeats before.bus.machine.arch))
      (fullImageRead20BufferCmpBeats before.bus.machine.arch)
      (fullImageRead20BufferCmpRetired profiles cursor before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed idle
      noAcknowledge none _ (fullImageRead20BufferCmpData cursor before) (fullImageRead20BufferCmpArch before.bus.machine.arch)
      rfl history (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 4 fullImageRead20BufferCmpDecoded.instruction
          (fullImageRead20BufferCmpData cursor before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_read20_buffer_cmp_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _
    (fullImageRead20BufferCmpRetired profiles cursor before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_read20_buffer_cmp_returned_frame (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory) :
    (fullImageRead20BufferCmpReturned profiles cursor before).bus.machine.arch = fullImageRead20BufferCmpArch before.bus.machine.arch ∧
    (fullImageRead20BufferCmpReturned profiles cursor before).bus.machine.prefetch = (fullImageGcGuardConsumed before.bus.machine cursor).prefetch ∧
    (fullImageRead20BufferCmpReturned profiles cursor before).bus.machine.arch.regs = before.bus.machine.arch.regs ∧
    (fullImageRead20BufferCmpReturned profiles cursor before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageRead20BufferCmpReturned profiles cursor before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageRead20BufferCmpReturned profiles cursor before).bus.machine.arch.ip = before.bus.machine.arch.ip+4 ∧
    (fullImageRead20BufferCmpReturned profiles cursor before).world = before.bus.machine.arch.memory ∧
    (fullImageRead20BufferCmpReturned profiles cursor before).inputs = before.inputs := by
  unfold fullImageRead20BufferCmpReturned fullImageRead20BufferCmpRetired fullImageRead20BufferCmpData fullImageGcGuardConsumed
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_read20_buffer_cmp_returned_control (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory) :
    (fullImageRead20BufferCmpReturned profiles cursor before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageRead20BufferCmpReturned profiles cursor before).bus.machine.mode = .running ∧
    (fullImageRead20BufferCmpReturned profiles cursor before).previousReset = before.previousReset ∧
    (fullImageRead20BufferCmpReturned profiles cursor before).phase = before.phase ∧
    (fullImageRead20BufferCmpReturned profiles cursor before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageRead20BufferCmpReturned profiles cursor before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageRead20BufferCmpReturned profiles cursor before).bus.machine.locked = false ∧
    (fullImageRead20BufferCmpReturned profiles cursor before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageRead20BufferCmpReturned profiles cursor before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  unfold fullImageRead20BufferCmpReturned fullImageRead20BufferCmpRetired fullImageRead20BufferCmpData fullImageGcGuardConsumed
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


theorem fullImage_read20_buffer_cmp_returned_stack_word (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory) (offset : Word) :
    SectorLisp.X86.loadWord (fullImageRead20BufferCmpReturned profiles cursor before).bus.machine.arch .ss offset =
      SectorLisp.X86.loadWord before.bus.machine.arch .ss offset := by
  obtain ⟨_,_,_,segments,memory,_⟩ := fullImage_read20_buffer_cmp_returned_frame profiles cursor before
  simp only [SectorLisp.X86.loadWord,segments,memory]


theorem fullImage_read20_buffer_cmp_returned_decision (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory)
    (noNmi : before.bus.machine.pending.nmi = false) (noIntr : before.inputs.intr = false)
    (noTrap : before.bus.machine.arch.flags.trap = false) :
    InterruptControl.chooseBoundary (fullImageRead20BufferCmpReturned profiles cursor before).bus.machine.arch.flags
      (fullImageRead20BufferCmpReturned profiles cursor before).bus.machine.pending
      (fullImageRead20BufferCmpReturned profiles cursor before).bus.machine.recognition
      (fullImageRead20BufferCmpReturned profiles cursor before).inputs.intr = .executeNext := by
  unfold fullImageRead20BufferCmpReturned fullImageRead20BufferCmpRetired fullImageRead20BufferCmpData fullImageGcGuardConsumed
  split
  all_goals
    cases sampling : profiles.trapSampling <;>
      simp [InputControl.afterInstruction,ExecutionPhases.retire,ExecutionPhases.begin,
        fullImageFreshFourEvenConsumed,fullImageFreshFourOddConsumed,fullImageRead20BufferCmpDecoded,
        Retirement.finishData,Retirement.needsQueueReset,Retirement.internalFor,Retirement.trapAt,
        Retirement.windowFor,ExecutionData.beginInstruction,fullImageRead20BufferCmpArch,ExecutionData.advance,
        ArithmeticBus.flagged,OperandBus.refresh,Arithmetic.aluFlags,Arithmetic.carryFlags,
        InterruptControl.chooseBoundary,SectorLisp.X86.setIp,sampling,noNmi,noIntr,noTrap]

theorem fullImage_read20_buffer_cmp_returned_noGrant (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory)
    (unlocked : before.bus.machine.locked = false)
    (noGrant : BusControl.grantDecision before.bus before.inputs.hold = none) :
    BusControl.grantDecision (fullImageRead20BufferCmpReturned profiles cursor before).bus
      (fullImageRead20BufferCmpReturned profiles cursor before).inputs.hold = none := by
  unfold fullImageRead20BufferCmpReturned fullImageRead20BufferCmpRetired fullImageRead20BufferCmpData fullImageGcGuardConsumed
  split <;>
    simpa [BusControl.grantDecision,InputControl.afterInstruction,ExecutionPhases.retire,fullImageRead20BufferCmpDecoded,
      Retirement.finishData,Retirement.needsQueueReset,ExecutionPhases.begin,ExecutionData.beginInstruction,
      fullImageFreshFourEvenConsumed,fullImageFreshFourOddConsumed,unlocked] using noGrant


theorem fullImage_read20_buffer_cmp_returned_ready (profiles : ExecutionData.Profiles) (cursor : Word)
    (before : InputControl.State Memory) (pre : FullImageNativeEventReady before before) :
    FullImageNativeEventReady before (fullImageRead20BufferCmpReturned profiles cursor before) := by
  obtain ⟨arch,prefetch,regs,segments,memory,ip,world,inputs⟩ := fullImage_read20_buffer_cmp_returned_frame profiles cursor before
  obtain ⟨owner,running,reset,phase,idle,ack,unlocked,nmi,trap⟩ := fullImage_read20_buffer_cmp_returned_control profiles cursor before
  exact ⟨world.trans memory.symm,inputs,owner.trans pre.owner,running,by rw [inputs];exact pre.noReset,
    reset.trans pre.previousReset,phase.trans pre.boundary,idle.trans pre.idle,ack.trans pre.acknowledge,unlocked,
    nmi.trans pre.noNmi,by rw [inputs];exact pre.noIntr,trap.trans pre.noTrap,
    fullImage_read20_buffer_cmp_returned_noGrant profiles cursor before pre.unlocked pre.noGrant,
    fullImage_read20_buffer_cmp_returned_decision profiles cursor before pre.noNmi pre.noIntr pre.noTrap⟩
end SlispCompiler.Correctness

#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_cmp_decode
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_cmp_fresh_read
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_boundary_aligned
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_cmp_flags
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_cmp_arch
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_cmp_action
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_cmp_event_step
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_cmp_returned_frame
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_cmp_returned_control
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_cmp_returned_stack_word
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_cmp_returned_decision
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_cmp_returned_noGrant
#print axioms SlispCompiler.Correctness.fullImage_read20_buffer_cmp_returned_ready
