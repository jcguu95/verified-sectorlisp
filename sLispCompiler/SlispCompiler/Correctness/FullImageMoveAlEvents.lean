import SlispCompiler.Correctness.FullImageMoveAlParse
import SlispCompiler.Correctness.FullImageMoveAlAction
import SlispCompiler.Correctness.FullNativeDispatchSemantic

/- Actual byte-immediate MOV AL with high AX byte preserved.
Aided by Muse Spark and Codex. -/
namespace SlispCompiler.Correctness
open SectorLisp SectorLisp.Intel8086
set_option maxRecDepth 262144
set_option maxHeartbeats 400000

def fullImageMoveAlData (queued : Bool) (site : Nat) (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.begin { before.bus with machine := fullImageMoveAlConsumed queued before.bus.machine site }
    before.bus.machine.arch.memory []

def fullImageMoveAlRetired (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Byte)
    (before : InputControl.State Memory) : ExecutionPhases.State Memory :=
  ExecutionPhases.retire profiles (fullImageMoveAlDecoded immediate).instruction before.bus.machine
    (fullImageMoveAlData queued site before)
    (fullImageMoveAlArch immediate before.bus.machine.arch)

def fullImageMoveAlReturned (queued : Bool) (profiles : ExecutionData.Profiles) (site : Nat) (immediate : Byte)
    (before : InputControl.State Memory) : InputControl.State Memory :=
  InputControl.afterInstruction before (fullImageMoveAlRetired queued profiles site immediate before) before.inputs

theorem fullImage_move_al_event_step (queued : Bool) {site : Nat} {immediate : Byte}
    {before : InputControl.State Memory} {environment : InterruptLifecycle.Environment Memory}
    (profiles : ExecutionData.Profiles) (haltProfile : InputControl.HaltTrapProfile) (waitProfile : InputControl.WaitResumeProfile)
    (bytes : FullImageMoveAlBytes immediate before.bus.machine site)
    (fixed : before.bus.machine.arch.segments .cs = 0x2000) (bound : site+2 ≤ 65536)
    (queue : before.bus.machine.prefetch.bytes = if queued then [0xb0] else [])
    (next : before.bus.machine.prefetch.nextOffset = BitVec.ofNat 16 (site+(if queued then 1 else 0)))
    (oddQueued : queued = true → site % 2 = 1) (owner : before.bus.machine.busOwner = .cpu)
    (platform : environment.platform = OperandBus.ramPlatform) (coherent : before.world = before.bus.machine.arch.memory)
    (running : before.bus.machine.mode = .running) (noReset : before.inputs.reset = false)
    (previousReset : before.previousReset = false) (boundary : before.phase = .boundary)
    (idle : before.bus.cycleActive = false) (noAcknowledge : before.bus.acknowledge = none)
    (decision : InterruptControl.chooseBoundary before.bus.machine.arch.flags before.bus.machine.pending
      before.bus.machine.recognition before.inputs.intr = .executeNext) :
    RunControl.Step environment profiles haltProfile waitProfile (.ordinary before)
      (.ordinary (.instruction (fullImageMoveAlEvents queued before.bus.machine site) [] [] before.inputs))
      (.ordinary (fullImageMoveAlReturned queued profiles site immediate before)) := by
  let parsed := fullImageMoveAlParsed immediate queued before.bus.machine site bytes fixed bound queue next oddQueued owner
  have dataArch : (fullImageMoveAlData queued site before).bus.machine.arch = before.bus.machine.arch := by
    cases queued <;> by_cases even : site % 2 = 0
    all_goals simp only [fullImageMoveAlData,fullImageMoveAlConsumed,even,ite_true,Bool.false_eq_true,ite_false] <;> rfl
  have epoch : InputControl.InstructionEpoch environment.platform profiles before.bus before.world before.inputs
      parsed.events [] [] (fullImageMoveAlRetired queued profiles site immediate before) before.inputs := by
    rw [platform,coherent]
    exact InputControl.InstructionEpoch.execute before.bus _ _ _ before.inputs before.inputs [] parsed idle noAcknowledge
      none [] (fullImageMoveAlData queued site before)
      (fullImageMoveAlArch immediate before.bus.machine.arch) rfl
      (EpochInput.Steps.refl _ _ noReset) (by
        change ExecutionData.Action OperandBus.ramPlatform profiles none 2 (fullImageMoveAlDecoded immediate).instruction
          (fullImageMoveAlData queued site before).bus.machine.arch _ _ _ _
        rw [dataArch]
        exact fullImage_move_al_action immediate profiles before.bus.machine.arch)
  have canOperate : InputControl.CanOperate before := by
    refine ⟨noReset,previousReset,?_⟩; rw [running]; decide
  exact RunControl.Step.ordinary _ _ _ (InputControl.Step.instruction before parsed.events [] []
    (fullImageMoveAlRetired queued profiles site immediate before) before.inputs canOperate boundary running decision epoch)


end SlispCompiler.Correctness
