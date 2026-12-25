import SlispCompiler.Correctness.FullImageNativeMovSiAxParse
import SlispCompiler.Correctness.FullImageGcGuardCmpEvents

set_option autoImplicit false
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageNativeMovSiAxArch (before : ArchitecturalState) : ArchitecturalState :=
  SectorLisp.X86.RuntimeCore.execute false (.base (.base (.core (.mov (.reg .si) (.reg .ax)))) ) 2 before

theorem fullImage_native_mov_si_ax_arch (before : ArchitecturalState) :
    fullImageNativeMovSiAxArch before=SectorLisp.X86.RuntimeCore.execute false (.base (.base (.core (.mov (.reg .si) (.reg .ax)))) ) 2 before := rfl

theorem fullImage_native_mov_si_ax_action (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageNativeMovSiAxDecoded).instruction
      before before.memory [] (fullImageNativeMovSiAxArch before) before.memory := by
  exact ExecutionData.Action.transfer _ _ _ _ _ _
    (TransferBus.Action.mov .word before (.reg .si) (.operand (.reg .ax))
      (before.regs .ax) before.memory before.memory before.memory [] []
      (SectorLisp.X86.setReg before .si (before.regs .ax)) trivial
      (TransferBus.SourceRead.operand (.reg .ax : Operand .word) (before.regs .ax) before.memory before.memory []
        (OperandBus.Read.wordRegister .ax before.memory))
      (OperandBus.Write.wordRegister .si (before.regs .ax) before.memory))


def fullImageNativeMovSiAxData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageNativeMovSiAxConsumed queued before.bus.machine site }
    before.bus.machine.arch.memory []

def fullImageNativeMovSiAxRetired (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) 
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageNativeMovSiAxDecoded).instruction before.bus.machine
    (fullImageNativeMovSiAxData queued site before)
    (fullImageNativeMovSiAxArch before.bus.machine.arch)

def fullImageNativeMovSiAxReturned (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) 
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageNativeMovSiAxRetired queued profiles site before) before.inputs

theorem fullImage_native_mov_si_ax_event_step (queued : Bool) {site : Nat} 
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageNativeMovSiAxBytes before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+2 ≤ 65536)
    (queue : before.bus.machine.prefetch.bytes = if queued then [0x89] else [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageNativeMovSiAxEvents queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageNativeMovSiAxReturned queued profiles site before)) := by
  let parsed := fullImageNativeMovSiAxParsed queued before.bus.machine site bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageNativeMovSiAxData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImageNativeMovSiAxData,fullImageNativeMovSiAxConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageNativeMovSiAxRetired queued profiles site before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageNativeMovSiAxData queued site before)
      (fullImageNativeMovSiAxArch before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageNativeMovSiAxDecoded).instruction
          (fullImageNativeMovSiAxData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_native_mov_si_ax_action profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageNativeMovSiAxRetired queued profiles site before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness
