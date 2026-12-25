import SlispCompiler.Correctness.FullImageGcCmpEventBridge

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageGcMovDecoded : Decoded := {
  rawPrefixes := []
  prefixAssessment := assessPrefixes []
  instruction := .mov .word (.reg .cx) (.operand (.reg .di))
  formValid := by decide
  length := 2
  remaining := [] }

theorem fullImageGcMov_intel_decode :
    SectorLisp.Intel8086.decode [0x89,0xf9] = .ok fullImageGcMovDecoded := rfl

/-- Consume the opcode retained by REP and fetch only the next actual
aligned word. The high byte is the following POP DX opcode, not MOV data. -/
def fullCompile_gc_mov_parsed {text : String} {image : Image} {machine : Machine}
    (compiled : Full.compile text = .ok image) (runtime : RuntimePatchesLoaded image machine.arch)
    (cs : machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : machine.prefetch.bytes = [0x89]) (next : machine.prefetch.nextOffset = 466)
    (owner : machine.busOwner = .cpu) :
    ExecutionData.Parsed OperandBus.ramPlatform machine
      (fullImageGcPairConsumed machine 466 0x5af9) machine.arch.memory machine.arch.memory := by
  have loaded := fullCompile_gcCall_originalWindow compiled runtime
    (offset := 465) (by decide) (by decide)
  have byte0 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 466) = 0xf9 := by
    simpa [show SectorLisp.X86.binaryByte 466 = 249 by rfl] using loaded 1 (by decide)
  have byte1 : machine.arch.memory (SectorLisp.X86.physical
      (BitVec.ofNat 16 image.executionSegment) 467) = 0x5a := by
    simpa [show SectorLisp.X86.binaryByte 467 = 90 by rfl] using loaded 2 (by decide)
  have actualWord : SectorLisp.X86.read16 machine.arch.memory
      (SectorLisp.X86.physical (machine.arch.segments .cs) 466) = 0x5af9 := by
    rw [cs]
    unfold SectorLisp.X86.read16
    rw [show SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 466+1 =
      SectorLisp.X86.physical (BitVec.ofNat 16 image.executionSegment) 467 by
        rw [(fullCompile_loaderCertificate compiled).addresses.executionSegment]; decide]
    rw [byte0,byte1]
    rfl
  have segment := (fullCompile_loaderCertificate compiled).addresses.executionSegment
  exact {
    events := fullImageGcPairEvents machine 466 0x89 0x5af9
    bytes := [0x89,0xf9]
    decoded := fullImageGcMovDecoded
    actualParse := fullImageGcMov_intel_decode
    exhausted := rfl
    read := fullImageGc_queued_pair queued next owner
      (by simp [BusAccess.Target.aligned,SectorLisp.X86.physical,cs,segment]) actualWord }

def fullImageGcMovArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.execute (.mov (.reg .cx) (.reg .di)) 2 before

theorem fullImageGc_mov_action (profiles : ExecutionData.Profiles)
    (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2
      fullImageGcMovDecoded.instruction before before.memory []
      (fullImageGcMovArch before) before.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.mov .word before (.reg .cx) (.operand (.reg .di))
      (before.regs .di) before.memory before.memory before.memory [] []
      (SectorLisp.X86.setReg before .cx (before.regs .di)) trivial
      (TransferBus.SourceRead.operand (.reg .di : Operand .word) (before.regs .di) before.memory before.memory []
        (OperandBus.Read.wordRegister .di before.memory))
      (OperandBus.Write.wordRegister .cx (before.regs .di) before.memory))

def fullImageGcMovData (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin
    { before.bus with machine := fullImageGcPairConsumed before.bus.machine 466 0x5af9 }
    before.bus.machine.arch.memory []

def fullImageGcMovRetired (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles fullImageGcMovDecoded.instruction before.bus.machine
    (fullImageGcMovData before) (fullImageGcMovArch before.bus.machine.arch)

def fullImageGcMovReturned (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageGcMovRetired profiles before) before.inputs

theorem fullCompile_gc_mov_event_step {text : String} {image : Image}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile)
    (waitProfile : InputControl.WaitResumeProfile)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (queued : before.bus.machine.prefetch.bytes = [0x89])
    (next : before.bus.machine.prefetch.nextOffset = 466)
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
      (.ordinary (.instruction (fullImageGcPairEvents before.bus.machine 466 0x89 0x5af9)
        [] [] before.inputs)) (.ordinary (fullImageGcMovReturned profiles before)) := by
  let parsed := fullCompile_gc_mov_parsed compiled runtime cs queued next owner
  have epoch : InputControl.InstructionEpoch environment.platform profiles
      before.bus before.world before.inputs parsed.events [] []
      (fullImageGcMovRetired profiles before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs []
      parsed idle noAcknowledge none [] (fullImageGcMovData before)
      (fullImageGcMovArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl (fullImageGcMovData before) before.inputs noReset)
      (fullImageGc_mov_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩
    rw [running]
    decide
  exact RunControl.Step.ordinary _ _ _
    (InputControl.Step.instruction before parsed.events [] []
      (fullImageGcMovRetired profiles before) before.inputs canOperate boundary running decision epoch)

theorem fullImageGc_mov_returned_frame (profiles : ExecutionData.Profiles)
    (before : InputControl.State Memory) :
    (fullImageGcMovReturned profiles before).bus.machine.prefetch.bytes = [0x5a] ∧
    (fullImageGcMovReturned profiles before).bus.machine.prefetch.nextOffset = 468 ∧
    (fullImageGcMovReturned profiles before).bus.machine.arch.regs .cx = before.bus.machine.arch.regs .di ∧
    (fullImageGcMovReturned profiles before).bus.machine.arch.segments = before.bus.machine.arch.segments ∧
    (fullImageGcMovReturned profiles before).bus.machine.arch.memory = before.bus.machine.arch.memory ∧
    (fullImageGcMovReturned profiles before).bus.machine.arch.ip = before.bus.machine.arch.ip + 2 ∧
    (fullImageGcMovReturned profiles before).bus.machine.arch.flags = before.bus.machine.arch.flags := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fullCompile_gc_mov_returned_core {text : String} {image : Image}
    (profiles : ExecutionData.Profiles) (before : InputControl.State Memory)
    (compiled : Full.compile text = .ok image)
    (runtime : RuntimePatchesLoaded image before.bus.machine.arch)
    (cs : before.bus.machine.arch.segments .cs = BitVec.ofNat 16 image.executionSegment)
    (entry : before.bus.machine.arch.ip = 465) :
    SectorLisp.X86.ArchitectureCore.Step before.bus.machine.arch
      (fullImageGcMovReturned profiles before).bus.machine.arch := by
  exact fullImageGcOriginal_core_step
    (fullCompile_gcCall_originalWindow compiled runtime (offset := 465) (by decide) (by decide))
    cs entry (by decide) (by decide) (by intro suffix; rfl)

end SlispCompiler.Correctness
