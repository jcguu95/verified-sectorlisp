import SlispCompiler.Correctness.FullImageRead22BufferCmpParse
import SlispCompiler.Correctness.FullImageGcGuardCmpEvents
import SlispCompiler.Correctness.FullImageGetTokenBufferGuard
set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 1000000
/- Real label22 boundary-word RAM read, CMP flags and retirement.
aided by Muse Spark and Codex. -/
def fullImageRead22BufferCmpBoundaryAddress (st : ArchitecturalState) : Address :=
  SectorLisp.X86.physical (st.segments .ds) 0xfffe

def fullImageRead22BufferCmpBoundaryWord (st : ArchitecturalState) : Word :=
  SectorLisp.X86.read16 st.memory (fullImageRead22BufferCmpBoundaryAddress st)

def fullImageRead22BufferCmpBeats (st : ArchitecturalState) : List BusAccess.Beat :=
  [.readAlignedWord (.memory (fullImageRead22BufferCmpBoundaryAddress st)) (fullImageRead22BufferCmpBoundaryWord st)]

theorem fullImage_read22_buffer_cmp_boundary_aligned (st : ArchitecturalState) :
    (BusAccess.Target.memory (fullImageRead22BufferCmpBoundaryAddress st)).aligned = true := by
  simp [fullImageRead22BufferCmpBoundaryAddress,BusAccess.Target.aligned,SectorLisp.X86.physical,
    Nat.add_mod,Nat.mul_mod]

def fullImageRead22BufferCmpArch (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
    (Arithmetic.aluFlags .word .cmp (before.regs .di) (fullImageRead22BufferCmpBoundaryWord before)
      before.flags false)) 4

theorem fullImage_read22_buffer_cmp_arch (before : ArchitecturalState) :
    fullImageRead22BufferCmpArch before = SectorLisp.X86.RuntimeCore.execute false nativeGetTokenBufferCmp 4 before := by
  unfold fullImageRead22BufferCmpArch
  rw [fullImageGc_guard_cmp_flags]
  rfl

/-- Read the actual DS:FFFC boundary word; CMP writes only flags. -/
theorem fullImage_read22_buffer_cmp_action (profiles : ExecutionData.Profiles)
    (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 4 fullImageRead22BufferCmpDecoded.instruction
      before before.memory (fullImageRead22BufferCmpBeats before)
      (fullImageRead22BufferCmpArch before) before.memory := by
  have address : OperandBus.freeze before none (.mem ⟨.direct,0xfffe,.word⟩ : Operand .word) =
      .memory (fullImageRead22BufferCmpBoundaryAddress before) := by
    simp [OperandBus.freeze,operandAddress,effectiveOffset,EA16.defaultSegment,
      fullImageRead22BufferCmpBoundaryAddress]
  apply ExecutionData.Action.arithmetic
  apply ArithmeticBus.Action.compare .word (.reg .di) (.operand (.mem ⟨.direct,0xfffe,.word⟩))
    before before.memory before.memory before.memory (before.regs .di)
    (fullImageRead22BufferCmpBoundaryWord before) [] (fullImageRead22BufferCmpBeats before)
  · exact OperandBus.Read.wordRegister .di before.memory
  · apply ArithmeticBus.ReadSource.operand
    rw [address]
    exact OperandBus.Read.wordMemory _ _ _ _ _
      (BusAccess.ReadWord.aligned _ _ _ _ (fullImage_read22_buffer_cmp_boundary_aligned before)
        (BusAccess.RamStep.readWord before.memory (fullImageRead22BufferCmpBoundaryAddress before)))

def fullImageRead22BufferCmpData (cursor : Word) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageGcGuardConsumed before.bus.machine cursor }
    before.bus.machine.arch.memory []

def fullImageRead22BufferCmpRetired (profiles : ExecutionData.Profiles) (cursor : Word)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageRead22BufferCmpDecoded.instruction before.bus.machine
    (fullImageRead22BufferCmpData cursor before) (fullImageRead22BufferCmpArch before.bus.machine.arch)

def fullImageRead22BufferCmpReturned (profiles : ExecutionData.Profiles) (cursor : Word)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageRead22BufferCmpRetired profiles cursor before) before.inputs

/-- Both instruction alignments share the same actual operand bus epoch and
CMP retirement. No successful parse or execution history is a premise. -/
theorem fullCompile_read22_buffer_cmp_event_step {text : String} {image : Image} {target : Nat}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (code : CodeBytesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (found : lookupLabel image.labels 22 = .ok target)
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
        (fullImageGcReadEpochEvents (fullImageRead22BufferCmpBeats before.bus.machine.arch))
        (fullImageRead22BufferCmpBeats before.bus.machine.arch) before.inputs))
      (.ordinary (fullImageRead22BufferCmpReturned profiles (BitVec.ofNat 16 target) before)) := by
  let cursor := BitVec.ofNat 16 target
  let parsed := fullCompile_read22_buffer_cmp_fresh_parsed compiled code cs found fresh next owner
  have dataArch : (fullImageRead22BufferCmpData cursor before).bus.machine.arch = before.bus.machine.arch := by
    unfold fullImageRead22BufferCmpData fullImageGcGuardConsumed
    split <;> rfl
  have dataOwner : (fullImageRead22BufferCmpData cursor before).bus.machine.busOwner = .cpu := by
    unfold fullImageRead22BufferCmpData fullImageGcGuardConsumed
    split <;> exact owner
  have dataGrant : BusControl.grantDecision (fullImageRead22BufferCmpData cursor before).bus before.inputs.hold = none := by
    unfold fullImageRead22BufferCmpData fullImageGcGuardConsumed
    split <;> simpa [ExecutionPhases.begin,ExecutionData.beginInstruction,ExecutionData.hasLock,
      fullImageFreshFourEvenConsumed,fullImageFreshFourOddConsumed,BusControl.grantDecision] using noGrant
  have response : BusAccess.RamStep (fullImageRead22BufferCmpData cursor before).world
      (.readAlignedWord (.memory (fullImageRead22BufferCmpBoundaryAddress before.bus.machine.arch))
        (fullImageRead22BufferCmpBoundaryWord before.bus.machine.arch))
      (fullImageRead22BufferCmpData cursor before).world := BusAccess.RamStep.readWord _ _
  have history := fullImageGcReadBeat_epoch (before := fullImageRead22BufferCmpData cursor before)
    (inputs := before.inputs) rfl noReset dataOwner idle dataGrant (by rw [dataArch]; rfl) response
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events (fullImageGcReadEpochEvents (fullImageRead22BufferCmpBeats before.bus.machine.arch))
      (fullImageRead22BufferCmpBeats before.bus.machine.arch)
      (fullImageRead22BufferCmpRetired profiles cursor before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs _ parsed idle
      noAcknowledge none _ (fullImageRead22BufferCmpData cursor before) (fullImageRead22BufferCmpArch before.bus.machine.arch)
      rfl history (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 4 fullImageRead22BufferCmpDecoded.instruction
          (fullImageRead22BufferCmpData cursor before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_read22_buffer_cmp_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events _ _
    (fullImageRead22BufferCmpRetired profiles cursor before) before.inputs canOperate boundary running decision epoch)

theorem fullImage_read22_buffer_cmp_returned_frame (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory) :
    (fullImageRead22BufferCmpReturned profiles cursor before).bus.machine.arch = fullImageRead22BufferCmpArch before.bus.machine.arch ∧
    (fullImageRead22BufferCmpReturned profiles cursor before).bus.machine.prefetch = (fullImageGcGuardConsumed before.bus.machine cursor).prefetch ∧
    (fullImageRead22BufferCmpReturned profiles cursor before).bus.machine.arch.regs = before.bus.machine.arch.regs ∧
    (fullImageRead22BufferCmpReturned profiles cursor before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageRead22BufferCmpReturned profiles cursor before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageRead22BufferCmpReturned profiles cursor before).bus.machine.arch.ip = before.bus.machine.arch.ip+4 ∧
    (fullImageRead22BufferCmpReturned profiles cursor before).world = before.bus.machine.arch.memory ∧
    (fullImageRead22BufferCmpReturned profiles cursor before).inputs = before.inputs := by
  unfold fullImageRead22BufferCmpReturned fullImageRead22BufferCmpRetired fullImageRead22BufferCmpData fullImageGcGuardConsumed
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullImage_read22_buffer_cmp_returned_control (profiles : ExecutionData.Profiles)
    (cursor : Word) (before : InputControl.State Memory) :
    (fullImageRead22BufferCmpReturned profiles cursor before).bus.machine.busOwner = before.bus.machine.busOwner ∧
    (fullImageRead22BufferCmpReturned profiles cursor before).bus.machine.mode = .running ∧
    (fullImageRead22BufferCmpReturned profiles cursor before).previousReset = before.previousReset ∧
    (fullImageRead22BufferCmpReturned profiles cursor before).phase = before.phase ∧
    (fullImageRead22BufferCmpReturned profiles cursor before).bus.cycleActive = before.bus.cycleActive ∧
    (fullImageRead22BufferCmpReturned profiles cursor before).bus.acknowledge = before.bus.acknowledge ∧
    (fullImageRead22BufferCmpReturned profiles cursor before).bus.machine.locked = false ∧
    (fullImageRead22BufferCmpReturned profiles cursor before).bus.machine.pending.nmi = before.bus.machine.pending.nmi ∧
    (fullImageRead22BufferCmpReturned profiles cursor before).bus.machine.arch.flags.trap = before.bus.machine.arch.flags.trap := by
  unfold fullImageRead22BufferCmpReturned fullImageRead22BufferCmpRetired fullImageRead22BufferCmpData fullImageGcGuardConsumed
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SlispCompiler.Correctness
#print axioms SlispCompiler.Correctness.fullImage_read22_buffer_cmp_arch
#print axioms SlispCompiler.Correctness.fullCompile_read22_buffer_cmp_event_step
