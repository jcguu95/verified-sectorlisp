import SlispCompiler.Correctness.FullImageGcCallerMovEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcCallerXchgDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .xchg .word (.reg .ax) (.reg .di)
  formValid := by decide
  length := 1
  remaining := [] }

def fullImageGcCallerXchgConsumed (machine : Machine) : Machine :=
  Prefetch.consume machine [] .firstByte

def fullImageGc_caller_xchg_parsed (machine : Machine) (queued : machine.prefetch.bytes = [0x97]) :
    ExecutionData.Parsed OperandBus.ramPlatform machine (fullImageGcCallerXchgConsumed machine)
      machine.arch.memory machine.arch.memory := {
  events := [.consumed true 0x97]
  bytes := [0x97]
  decoded := fullImageGcCallerXchgDecoded
  actualParse := rfl
  exhausted := rfl
  read := PrefetchBus.ReadBytes.consume true machine _ _ _ 0x97 [] [] [] queued
    (PrefetchBus.ReadBytes.done false _ _) }

def fullImageGcCallerXchgArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.xchgReg .ax .di) 1 before

/-- Register XCHG reads both original values before either write. -/
theorem fullImageGc_caller_xchg_action (profiles : ExecutionData.Profiles)
    (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 1
      fullImageGcCallerXchgDecoded.instruction before before.memory []
      (fullImageGcCallerXchgArch before) before.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.xchg .word before (.reg .ax) (.reg .di)
      (before.regs .ax) (before.regs .di) before.memory before.memory before.memory
      before.memory before.memory [] [] [] []
      (SectorLisp.X86.setReg before .ax (before.regs .di))
      (SectorLisp.X86.setReg (SectorLisp.X86.setReg before .ax (before.regs .di)) .di (before.regs .ax))
      trivial (OperandBus.Read.wordRegister .ax before.memory)
      (OperandBus.Read.wordRegister .di before.memory)
      (OperandBus.Write.wordRegister .ax (before.regs .di) before.memory)
      (OperandBus.Write.wordRegister .di (before.regs .ax) before.memory))

def fullImageGcCallerXchgData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageGcCallerXchgConsumed before.bus.machine }
    before.bus.machine.arch.memory []

def fullImageGcCallerXchgRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageGcCallerXchgDecoded.instruction before.bus.machine
    (fullImageGcCallerXchgData before) (fullImageGcCallerXchgArch before.bus.machine.arch)

def fullImageGcCallerXchgReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageGcCallerXchgRetired profiles before) before.inputs

/-- The actual MOV-refilled queue supplies97; consuming it leaves the
natural empty raw452 queue required by the following CALL. -/
theorem fullImageGc_caller_xchg_event_step
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (queued : before.bus.machine.prefetch.bytes = [0x97])
    (platform : environment.platform = OperandBus.ramPlatform)
    (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running)
    (noReset : before.inputs.reset = false) (previousReset : before.previousReset = false)
    (boundary : before.phase = .boundary) (idle : before.bus.cycleActive = false)
    (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags
      before.bus.machine.pending before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction [.consumed true 0x97] [] [] before.inputs))
      (.ordinary (fullImageGcCallerXchgReturned profiles before)) := by
  let parsed := fullImageGc_caller_xchg_parsed before.bus.machine queued
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events [] []
      (fullImageGcCallerXchgRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs []
      parsed idle noAcknowledge none [] (fullImageGcCallerXchgData before)
      (fullImageGcCallerXchgArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl (fullImageGcCallerXchgData before) before.inputs noReset)
      (fullImageGc_caller_xchg_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events [] []
      (fullImageGcCallerXchgRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImageGc_caller_xchg_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageGcCallerXchgReturned profiles before).bus.machine.prefetch.bytes = [] ∧
    (fullImageGcCallerXchgReturned profiles before).bus.machine.prefetch.nextOffset = before.bus.machine.prefetch.nextOffset ∧
    (fullImageGcCallerXchgReturned profiles before).bus.machine.arch.regs .ax = before.bus.machine.arch.regs .di ∧
    (fullImageGcCallerXchgReturned profiles before).bus.machine.arch.regs .di = before.bus.machine.arch.regs .ax ∧
    (fullImageGcCallerXchgReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageGcCallerXchgReturned profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageGcCallerXchgReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags ∧
    (fullImageGcCallerXchgReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip+1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullCompile_gc_caller_xchg_returned_core {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 451) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcCallerXchgReturned profiles before).bus.machine.arch := by
  exact fullImageGcOriginal_core_step
    (fullCompile_gcCall_originalWindow compiled runtime (offset := 451) (by decide) (by decide))
    cs entry (by decide) (by decide) (by intro suffix; cases suffix <;> rfl)

end SlispCompiler.Correctness
