import SlispCompiler.Correctness.FullImageNativeMoveDiParse
import SlispCompiler.Correctness.FullImageGcGuardCmpEvents

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageNativeMoveDiArch (immediate : Word) (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.RuntimeCore.execute false (.moveWordImmediate .di immediate) 3 before

theorem fullImage_native_move_di_arch (immediate : Word) (before : ArchitecturalState) :
    fullImageNativeMoveDiArch immediate before=SectorLisp.X86.RuntimeCore.execute false (.moveWordImmediate .di immediate) 3 before := rfl

theorem fullImage_native_move_di_action (immediate : Word) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 3 (fullImageNativeMoveDiDecoded immediate).instruction
      before before.memory [] (fullImageNativeMoveDiArch immediate before) before.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.mov .word before (.reg .di) (.immediate immediate) immediate
      before.memory before.memory before.memory [] [] (SectorLisp.X86.setReg before .di immediate)
      trivial (TransferBus.SourceRead.immediate (width := .word) immediate before.memory)
      (OperandBus.Write.wordRegister .di immediate before.memory))

def fullImageNativeMoveDiData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageNativeMoveDiConsumed queued before.bus.machine site }
    before.bus.machine.arch.memory []

def fullImageNativeMoveDiRetired (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Word)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageNativeMoveDiDecoded immediate).instruction before.bus.machine
    (fullImageNativeMoveDiData queued site before)
    (fullImageNativeMoveDiArch immediate before.bus.machine.arch)

def fullImageNativeMoveDiReturned (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Word)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageNativeMoveDiRetired queued profiles site immediate before) before.inputs

theorem fullImage_native_move_di_event_step (queued : Bool) {site : Nat} {immediate : Word}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageNativeMoveDiBytes before.bus.machine site immediate)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+3 ≤ 65536)
    (queue : before.bus.machine.prefetch.bytes = if queued then [0xbf] else [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageNativeMoveDiEvents queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageNativeMoveDiReturned queued profiles site immediate before)) := by
  let parsed := fullImageNativeMoveDiParsed queued before.bus.machine site immediate bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageNativeMoveDiData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImageNativeMoveDiData,fullImageNativeMoveDiConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageNativeMoveDiRetired queued profiles site immediate before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageNativeMoveDiData queued site before)
      (fullImageNativeMoveDiArch immediate before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 3 (fullImageNativeMoveDiDecoded immediate).instruction
          (fullImageNativeMoveDiData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_native_move_di_action immediate profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageNativeMoveDiRetired queued profiles site immediate before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness
