import SlispCompiler.Correctness.FullImageGcPrepArithmetic

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

inductive FullImageGcPrepKind where
  | mov | add | sub
  deriving DecidableEq

namespace FullImageGcPrepKind
def offset : FullImageGcPrepKind → Nat | .mov => 455 | .add => 457 | .sub => 459
def cursor : FullImageGcPrepKind → Word | .mov => 456 | .add => 458 | .sub => 460
def opcode : FullImageGcPrepKind → Byte | .mov => 0x89 | .add => 0x00 | .sub => 0x29
def fetchWord : FullImageGcPrepKind → Word | .mov => 0x00d7 | .add => 0x29d2 | .sub => 0x3cf1
def instruction : FullImageGcPrepKind → Instruction
  | .mov => .mov .word (.reg .di) (.operand (.reg .dx))
  | .add => .alu .add .byte (.reg .dl) (.operand (.reg .dl))
  | .sub => .alu .sub .word (.reg .cx) (.operand (.reg .si))
def coreInstruction : FullImageGcPrepKind → SectorLisp.X86.Instruction
  | .mov => .mov (.reg .di) (.reg .dx)
  | .add => .aluByte .add .dl (.reg .dl)
  | .sub => .alu .sub (.reg .cx) (.reg .si)
def decoded (kind : FullImageGcPrepKind) : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := kind.instruction
  formValid := by cases kind <;> decide
  length := 2
  remaining := [] }
end FullImageGcPrepKind

theorem fullImageGc_prep_decode (kind : FullImageGcPrepKind) :
    decode [kind.opcode,BusAccess.lowByte kind.fetchWord] = .ok kind.decoded := by
  cases kind <;> rfl

def fullCompile_gc_prep_parsed {text : String} {image : Image} {machine : Machine}
    (kind : FullImageGcPrepKind) (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : machine.prefetch.bytes = [kind.opcode])
    (next : machine.prefetch.nextOffset = kind.cursor) (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine
      (fullImageGcPairConsumed machine kind.cursor kind.fetchWord)
      machine.arch.memory machine.arch.memory := by
  have loaded := fullCompile_gcCall_originalWindow compiled runtime
    (offset := kind.offset) (by cases kind <;> decide) (by cases kind <;> decide)
  have byte0 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) kind.cursor) = BusAccess.lowByte kind.fetchWord := by
    cases kind <;> exact loaded 1 (by decide)
  have byte1 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) (kind.cursor+1)) = BusAccess.highByte kind.fetchWord := by
    cases kind <;> exact loaded 2 (by decide)
  have actualWord : SectorLisp.X86.read16 machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) kind.cursor) = kind.fetchWord := by
    rw [cs]
    unfold SectorLisp.X86.read16
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) kind.cursor+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) (kind.cursor+1) by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]
        cases kind <;> decide]
    rw [byte0,byte1]
    cases kind <;> rfl
  exact {
    events := fullImageGcPairEvents machine kind.cursor kind.opcode kind.fetchWord
    bytes := [kind.opcode,BusAccess.lowByte kind.fetchWord]
    decoded := kind.decoded
    actualParse := fullImageGc_prep_decode kind
    exhausted := rfl
    read := fullImageGc_queued_pair queued next owner
      (by simp [BusAccess.Target.aligned,SectorLisp.X86.physical,cs,
        (fullCompile_loaderCertificate compiled).addresses.executionSegment]
          <;> cases kind <;> decide) actualWord }

def fullImageGcPrepArch (kind : FullImageGcPrepKind) (before : ArchitecturalState) : ArchitecturalState :=
  match kind with
  | .mov => SectorLisp.X86.execute (.mov (.reg .di) (.reg .dx)) 2 before
  | .add => ExecutionData.advance before
      (SectorLisp.X86.writeByteReg
        (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
          (Arithmetic.aluFlags .byte .add (SectorLisp.X86.readByteReg before .dl)
            (SectorLisp.X86.readByteReg before .dl) before.flags false)) .dl
        (Arithmetic.aluResult .byte .add (SectorLisp.X86.readByteReg before .dl)
          (SectorLisp.X86.readByteReg before .dl) before.flags.carry)) 2
  | .sub => ExecutionData.advance before
      (SectorLisp.X86.setReg
        (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
          (Arithmetic.aluFlags .word .sub (before.regs .cx) (before.regs .si) before.flags false)) .cx
        (Arithmetic.aluResult .word .sub (before.regs .cx) (before.regs .si) before.flags.carry)) 2

theorem fullImageGc_prep_arch (kind : FullImageGcPrepKind) (before : ArchitecturalState) :
    fullImageGcPrepArch kind before = SectorLisp.X86.execute kind.coreInstruction 2 before := by
  cases kind with
  | mov => rfl
  | add => unfold fullImageGcPrepArch; rw [fullImageGc_add_dl_flags,fullImageGc_add_dl_result]; rfl
  | sub => unfold fullImageGcPrepArch; rw [fullImageGc_sub_word_flags,fullImageGc_sub_word_result]; rfl

theorem fullImageGc_prep_action (kind : FullImageGcPrepKind) (profiles : ExecutionData.Profiles)
    (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 kind.instruction
      before before.memory [] (fullImageGcPrepArch kind before) before.memory := by
  cases kind with
  | mov =>
    exact ExecutionData.Action.transfer _ _ _ _ _ _
      (TransferBus.Action.mov .word before (.reg .di) (.operand (.reg .dx))
        (before.regs .dx) before.memory before.memory before.memory [] []
        (SectorLisp.X86.setReg before .di (before.regs .dx)) trivial
        (TransferBus.SourceRead.operand (.reg .dx : Operand .word) (before.regs .dx)
          before.memory before.memory [] (OperandBus.Read.wordRegister .dx before.memory))
        (OperandBus.Write.wordRegister .di (before.regs .dx) before.memory))
  | add =>
    exact ExecutionData.Action.arithmetic _ _ _ _ _ _
      (ArithmeticBus.Action.aluWrite .add .byte (.reg .dl) (.operand (.reg .dl)) before _
        before.memory before.memory before.memory before.memory
        (SectorLisp.X86.readByteReg before .dl) (SectorLisp.X86.readByteReg before .dl) [] [] [] false rfl
        (OperandBus.Read.byteRegister .dl before.memory)
        (ArithmeticBus.ReadSource.operand (.reg .dl : Operand .byte) _ _ _ []
          (OperandBus.Read.byteRegister .dl before.memory))
        (OperandBus.Write.byteRegister .dl _ before.memory))
  | sub =>
    exact ExecutionData.Action.arithmetic _ _ _ _ _ _
      (ArithmeticBus.Action.aluWrite .sub .word (.reg .cx) (.operand (.reg .si)) before _
        before.memory before.memory before.memory before.memory
        (before.regs .cx) (before.regs .si) [] [] [] false rfl
        (OperandBus.Read.wordRegister .cx before.memory)
        (ArithmeticBus.ReadSource.operand (.reg .si : Operand .word) _ _ _ []
          (OperandBus.Read.wordRegister .si before.memory))
        (OperandBus.Write.wordRegister .cx _ before.memory))

def fullImageGcPrepData (kind : FullImageGcPrepKind) (before : InputControl.State Memory) :
    ExecutionPhases.State Memory :=
  ExecutionPhases.begin
    { before.bus with machine := fullImageGcPairConsumed before.bus.machine kind.cursor kind.fetchWord }
    before.bus.machine.arch.memory []

def fullImageGcPrepRetired (kind : FullImageGcPrepKind) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles kind.instruction before.bus.machine
    (fullImageGcPrepData kind before) (fullImageGcPrepArch kind before.bus.machine.arch)

def fullImageGcPrepReturned (kind : FullImageGcPrepKind) (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageGcPrepRetired kind profiles before) before.inputs

theorem fullCompile_gc_prep_event_step {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (kind : FullImageGcPrepKind) (profiles : ExecutionData.Profiles)
    (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : before.bus.machine.prefetch.bytes = [kind.opcode])
    (next : before.bus.machine.prefetch.nextOffset = kind.cursor) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageGcPairEvents before.bus.machine kind.cursor kind.opcode kind.fetchWord)
        [] [] before.inputs)) (.ordinary (fullImageGcPrepReturned kind profiles before)) := by
  let parsed := fullCompile_gc_prep_parsed kind compiled runtime cs queued next owner
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events [] []
      (fullImageGcPrepRetired kind profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs []
      parsed idle noAcknowledge none [] (fullImageGcPrepData kind before)
      (fullImageGcPrepArch kind before.bus.machine.arch) rfl
      (EpochInput.Steps.refl (fullImageGcPrepData kind before) before.inputs noReset)
      (fullImageGc_prep_action kind profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events [] []
      (fullImageGcPrepRetired kind profiles before) before.inputs canOperate boundary running decision epoch)

end SlispCompiler.Correctness
