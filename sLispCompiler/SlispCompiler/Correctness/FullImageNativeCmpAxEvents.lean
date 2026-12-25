import SlispCompiler.Correctness.FullImageNativeCmpAxParse
import SlispCompiler.Correctness.FullImageGcGuardCmpEvents

namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageNativeCmpAxArch (immediate : Word) (before : ArchitecturalState) : ArchitecturalState :=
  ExecutionData.advance before (ArithmeticBus.flagged OperandBus.ramPlatform before before.memory
    (Arithmetic.aluFlags .word .cmp (before.regs .ax) immediate before.flags false)) 3

theorem fullImage_native_cmp_ax_arch (immediate : Word) (before : ArchitecturalState) :
    fullImageNativeCmpAxArch immediate before=SectorLisp.X86.RuntimeCore.execute false (.compareWordImmediate .ax immediate) 3 before := by
  unfold fullImageNativeCmpAxArch
  rw [fullImageGc_guard_cmp_flags]
  rfl

theorem fullImage_native_cmp_ax_action (immediate : Word) (profiles : ExecutionData.Profiles) (before : ArchitecturalState) :
    ExecutionData.Action OperandBus.ramPlatform profiles none 3 (fullImageNativeCmpAxDecoded immediate).instruction
      before before.memory [] (fullImageNativeCmpAxArch immediate before) before.memory := by
  exact ExecutionData.Action.arithmetic _ _ _ _ _ _
    (ArithmeticBus.Action.compare .word (.reg .ax) (.immediate immediate) before before.memory before.memory before.memory
      (before.regs .ax) immediate [] [] (OperandBus.Read.wordRegister .ax before.memory) (ArithmeticBus.ReadSource.immediate (width := .word) immediate before.memory))

def fullImageNativeCmpAxData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageNativeCmpAxConsumed queued before.bus.machine site }
    before.bus.machine.arch.memory []

def fullImageNativeCmpAxRetired (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Word)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageNativeCmpAxDecoded immediate).instruction before.bus.machine
    (fullImageNativeCmpAxData queued site before)
    (fullImageNativeCmpAxArch immediate before.bus.machine.arch)

def fullImageNativeCmpAxReturned (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Word)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageNativeCmpAxRetired queued profiles site immediate before) before.inputs

theorem fullImage_native_cmp_ax_event_step (queued : Bool) {site : Nat} {immediate : Word}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageNativeCmpAxBytes before.bus.machine site immediate)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+3 ≤ 65536)
    (queue : before.bus.machine.prefetch.bytes = if queued then [0x3d] else [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageNativeCmpAxEvents queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageNativeCmpAxReturned queued profiles site immediate before)) := by
  let parsed := fullImageNativeCmpAxParsed queued before.bus.machine site immediate bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageNativeCmpAxData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImageNativeCmpAxData,fullImageNativeCmpAxConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageNativeCmpAxRetired queued profiles site immediate before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageNativeCmpAxData queued site before)
      (fullImageNativeCmpAxArch immediate before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 3 (fullImageNativeCmpAxDecoded immediate).instruction
          (fullImageNativeCmpAxData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_native_cmp_ax_action immediate profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageNativeCmpAxRetired queued profiles site immediate before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness
