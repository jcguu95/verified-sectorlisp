import SlispCompiler.Correctness.FullImagePairlisCode
import SlispCompiler.Correctness.FullImageGcCallerMovEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImagePairlisEnvXchgDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .xchg .word (.reg .ax) (.reg .dx)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImagePairlisEnvXchgConsumed (machine : Machine) : Machine :=
  Prefetch.consume machine [] .firstByte

def fullImagePairlis_env_xchg_parsed (machine : Machine) (queued : machine.prefetch.bytes = [0x92]) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImagePairlisEnvXchgConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := [.consumed true 0x92]
  bytes := [0x92]
  decoded := fullImagePairlisEnvXchgDecoded
  actualParse := rfl
  exhausted := rfl
  read := PrefetchBus.ReadBytes.consume true machine _ _ _ 0x92 [] [] [] queued
    (PrefetchBus.ReadBytes.done false _ _) }

def fullImagePairlisEnvXchgArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.xchgReg .ax .dx) 1 before

/-- Register XCHG reads both original values before either write. -/
theorem fullImagePairlis_env_xchg_action (profiles : ExecutionData.Profiles)
    (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1
      fullImagePairlisEnvXchgDecoded.instruction before before.memory []
      (fullImagePairlisEnvXchgArch before) before.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.xchg .word before (.reg .ax) (.reg .dx)
      (before.regs .ax) (before.regs .dx) before.memory before.memory before.memory
      before.memory before.memory [] [] [] []
      (SectorLisp.X86.setReg before .ax (before.regs .dx))
      (SectorLisp.X86.setReg (SectorLisp.X86.setReg before .ax (before.regs .dx)) .dx (before.regs .ax))
      trivial (OperandBus.Read.wordRegister .ax before.memory)
      (OperandBus.Read.wordRegister .dx before.memory)
      (OperandBus.Write.wordRegister .ax (before.regs .dx) before.memory)
      (OperandBus.Write.wordRegister .dx (before.regs .ax) before.memory))

def fullImagePairlisEnvXchgData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImagePairlisEnvXchgConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImagePairlisEnvXchgRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImagePairlisEnvXchgDecoded.instruction before.bus.machine
    (fullImagePairlisEnvXchgData before) (fullImagePairlisEnvXchgArch before.bus.machine.arch)

def fullImagePairlisEnvXchgReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImagePairlisEnvXchgRetired profiles before) before.inputs

/-- Cons-return XCHG358 retains92; consuming it leaves the natural empty
raw360 queue required by the second CALL. -/
theorem fullImagePairlis_env_xchg_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (queued : before.bus.machine.prefetch.bytes = [0x92])
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction [.consumed true 0x92] [] [] before.inputs))
      (.ordinary (fullImagePairlisEnvXchgReturned profiles before)) := by
  let parsed := fullImagePairlis_env_xchg_parsed before.bus.machine queued
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events [] []
      (fullImagePairlisEnvXchgRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs []
      parsed idle noAcknowledge none [] (fullImagePairlisEnvXchgData before)
      (fullImagePairlisEnvXchgArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl (fullImagePairlisEnvXchgData before) before.inputs noReset)
      (fullImagePairlis_env_xchg_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events [] []
      (fullImagePairlisEnvXchgRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImagePairlis_env_xchg_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImagePairlisEnvXchgReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImagePairlisEnvXchgReturned profiles before).bus.machine.prefetch.nextOffset = before.bus.machine.prefetch.nextOffset ∧
    (fullImagePairlisEnvXchgReturned profiles before).bus.machine.arch.regs .ax = before.bus.machine.arch.regs .dx ∧
    (fullImagePairlisEnvXchgReturned profiles before).bus.machine.arch.regs .dx = before.bus.machine.arch.regs .ax ∧
    (fullImagePairlisEnvXchgReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImagePairlisEnvXchgReturned profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImagePairlisEnvXchgReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImagePairlisEnvXchgReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullCompile_pairlis_env_xchg_returned_core {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 359) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImagePairlisEnvXchgReturned profiles before).bus.machine.arch := by
  exact fullCompile_pairlis_site_core .environment false compiled runtime cs entry


end SlispCompiler.Correctness
